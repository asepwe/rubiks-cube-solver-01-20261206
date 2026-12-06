// Loader for the WebAssembly two-phase solver (solver.c -> solver.wasm).
// Three whole-cube rotations are prepared here as recolored facelet strings; the wasm module
// searches each rotation forward and inverse under node-counted budgets. Phase A seeds every
// rotation until each cube has an incumbent; phase B concentrates slices on the (cube, rotation)
// with the largest gap to its lower bound. Budgets count wasm search nodes, never the clock.
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const DEBUG_ON = !!process.env.RUBIK_DEBUG;
const DEBUG = DEBUG_ON ? (...a) => console.error(...a) : () => {};
const T0 = DEBUG_ON ? Date.now() : 0;
const lap = (label) => { if (DEBUG_ON) console.error(label, ((Date.now() - T0) / 1000).toFixed(2) + 's'); };

const GLOBAL_BUDGET = parseInt(process.env.RUBIK_BUDGET ?? '', 10) || 90000000;
const A_FRAC = parseFloat(process.env.RUBIK_AFRAC ?? '') || 0.12;

// ---- whole-cube rotations (three axes) ----
// Each facelet gets a 3D position (x: R+, y: U+, z: F+) and an outward normal, in Kociemba order.
// A rotation moves every sticker to (R pos, R normal); colours are then renamed so centres match
// the standard scheme, which turns the rotated cube into an ordinary cube on another axis.
const ROT = [];
{
  const SPEC = [
    { nor: [0, 1, 0], pairs: [[-1, -1], [0, -1], [1, -1], [-1, 0], [0, 0], [1, 0], [-1, 1], [0, 1], [1, 1]], mk: (a, b) => [a, 1, b] },
    { nor: [1, 0, 0], pairs: [[1, 1], [0, 1], [-1, 1], [1, 0], [0, 0], [-1, 0], [1, -1], [0, -1], [-1, -1]], mk: (a, b) => [1, b, a] },
    { nor: [0, 0, 1], pairs: [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]], mk: (a, b) => [a, b, 1] },
    { nor: [0, -1, 0], pairs: [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]], mk: (a, b) => [a, -1, b] },
    { nor: [-1, 0, 0], pairs: [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]], mk: (a, b) => [-1, b, a] },
    { nor: [0, 0, -1], pairs: [[1, 1], [0, 1], [-1, 1], [1, 0], [0, 0], [-1, 0], [1, -1], [0, -1], [-1, -1]], mk: (a, b) => [a, b, -1] },
  ];
  const POS = new Array(54), NOR = new Array(54);
  for (let f = 0; f < 6; f++) for (let n = 0; n < 9; n++) {
    POS[9 * f + n] = SPEC[f].mk(SPEC[f].pairs[n][0], SPEC[f].pairs[n][1]);
    NOR[9 * f + n] = SPEC[f].nor;
  }
  const keyOf = (p, n) => p[0] + ',' + p[1] + ',' + p[2] + ',' + n[0] + ',' + n[1] + ',' + n[2];
  const idxOf = new Map();
  for (let i = 0; i < 54; i++) idxOf.set(keyOf(POS[i], NOR[i]), i);
  const rots = [
    { f: (v) => v, fi: (v) => v },
    { f: ([x, y, z]) => [-y, x, z], fi: ([x, y, z]) => [y, -x, z] },
    { f: ([x, y, z]) => [x, z, -y], fi: ([x, y, z]) => [x, -z, y] },
  ];
  for (const r of rots) {
    const permTo = new Int32Array(54);
    for (let i = 0; i < 54; i++) permTo[i] = idxOf.get(keyOf(r.f(POS[i]), r.f(NOR[i])));
    const faceBack = new Int32Array(6);
    for (let fp = 0; fp < 6; fp++) {
      const nb = r.fi(NOR[9 * fp + 4]);
      for (let f = 0; f < 6; f++) {
        const nf = NOR[9 * f + 4];
        if (nf[0] === nb[0] && nf[1] === nb[1] && nf[2] === nb[2]) faceBack[fp] = f;
      }
    }
    ROT.push({ permTo, faceBack });
  }
}
function rotateFacelets(s, axis) {
  const { permTo } = ROT[axis];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[permTo[i]] = s[i];
  const cmap = {};
  for (let f = 0; f < 6; f++) cmap[out[9 * f + 4]] = 'URFDLB'[f];
  return out.map((ch) => cmap[ch]).join('');
}

// ---- wasm module ----
function loadWasmBytes() {
  const here = dirname(fileURLToPath(import.meta.url));
  const candidates = [join(here, 'solver.wasm'), '/bot/solver.wasm', join(process.cwd(), 'solver.wasm')];
  for (const p of candidates) if (existsSync(p)) return readFileSync(p);
  throw new Error('solver.wasm not found');
}
const { instance } = await WebAssembly.instantiate(loadWasmBytes(), {});
const W = instance.exports;
const mem = () => new Uint8Array(W.memory.buffer);
W.initTables();
lap('move tables');
W.initPruning();
lap('pruning');
W.initCornerPDB();
lap('corner PDB');
W.initEdgePDB();
lap('edge PDB');
const mitmCount = W.initMitm();
W.setOrderMode(parseInt(process.env.RUBIK_ORDER ?? '', 10) || 0);
lap('mitm ' + mitmCount);
DEBUG('wasm memory MB', (W.memory.buffer.byteLength / 1048576).toFixed(0));

// ---- cubes and slots (one slot per cube x rotation) ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

const cubes = [];
const slots = [];
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').replace(/[^URFDLB]/g, '').slice(0, 54);
  const cube = { id, bestLen: 99, best: null, globalLB: 0, slotIdx: [] };
  for (let axis = 0; axis < 3; axis++) {
    const slot = slots.length;
    const rotated = axis === 0 ? text : rotateFacelets(text, axis);
    const bytes = new TextEncoder().encode(rotated);
    mem().set(bytes, W.inPtr());
    W.setCube(slot);
    const s = { slot, cube, axis, lbMin: W.getLBMin(slot), lbMax: W.getLBMax(slot), nodes: 0, stalledBest: -1 };
    slots.push(s);
    cube.slotIdx.push(slot);
    if (s.lbMax > cube.globalLB) cube.globalLB = s.lbMax;
  }
  cubes.push(cube);
}
lap('parsed');

let usedNodes = 0;
function runSlot(s, budget) {
  const cube = s.cube;
  const len = W.solve(s.slot, budget, cube.bestLen);
  const nodes = W.statNodes(s.slot);
  usedNodes += nodes - s.nodes;
  s.nodes = nodes;
  if (len >= 0 && len < cube.bestLen) {
    const fb = ROT[s.axis].faceBack;
    const raw = mem().slice(W.outPtr(), W.outPtr() + len);
    cube.best = Array.from(raw, (m) => fb[(m / 3) | 0] * 3 + (m % 3));
    cube.bestLen = len;
    return true;
  }
  return false;
}

// Phase A: seed every rotation with small slices until each cube has an incumbent.
{
  const aBudget = Math.floor(GLOBAL_BUDGET * A_FRAC);
  for (const s of slots) runSlot(s, 30000);
  for (let round = 0; round < 40 && usedNodes < aBudget; round++) {
    let pending = false;
    for (const s of slots) {
      if (usedNodes >= aBudget) break;
      if (W.isProven(s.slot)) continue;
      if (s.cube.best !== null && s.nodes > 0) continue;
      if (s.cube.bestLen <= s.cube.globalLB) continue;
      pending = true;
      runSlot(s, 120000);
    }
    if (!pending) break;
  }
  for (const cube of cubes) {
    if (cube.best !== null) continue;
    const s = slots[cube.slotIdx[0]];
    const len = W.fallback(s.slot);
    s.nodes = W.statNodes(s.slot);
    if (len >= 0 && len < 99) {
      cube.best = Array.from(mem().slice(W.outPtr(), W.outPtr() + len));
      cube.bestLen = len;
    }
  }
}
lap('phase A used=' + usedNodes);

// Phase B: concentrate slices on the (cube, rotation) with the largest gap to its lower bound,
// weighted by the marginal score value of one move at the cube's current length.
{
  const B_SLICE = 600000;
  while (usedNodes < GLOBAL_BUDGET) {
    let pick = null, pickScore = 0;
    for (const s of slots) {
      const cube = s.cube;
      if (cube.bestLen <= cube.globalLB) continue;
      if (W.isProven(s.slot)) continue;
      if (s.stalledBest === cube.bestLen) continue;
      const gap = cube.bestLen - s.lbMin;
      if (gap <= 0) continue;
      let score = (gap * gap) / (cube.bestLen * cube.bestLen * cube.bestLen);
      score /= 1 + s.nodes / 4000000;
      if (W.getBestFound(s.slot) === cube.bestLen) score *= 1.5;
      if (score > pickScore) { pickScore = score; pick = s; }
    }
    if (!pick) break;
    const before = pick.nodes;
    runSlot(pick, Math.min(B_SLICE, GLOBAL_BUDGET - usedNodes));
    if (pick.nodes === before) pick.stalledBest = pick.cube.bestLen;
  }
}
for (const cube of cubes) {
  DEBUG(cube.id, 'best', cube.bestLen, 'lb', cube.globalLB,
    'slotNodes', cube.slotIdx.map((i) => slots[i].nodes).join(','),
    'endpoints', cube.slotIdx.map((i) => W.statEndpoints(i)).join(','),
    'proven', cube.slotIdx.map((i) => W.isProven(i)).join(''));
}
DEBUG('usedNodes', usedNodes, 'budget', GLOBAL_BUDGET, 'p1', W.statP1(0), 'p2', W.statP2(0));
lap('search done');

for (const cube of cubes) {
  mkdirSync(join(O, cube.id), { recursive: true });
  writeFileSync(join(O, cube.id, 'solution.txt'), (cube.best ?? []).map(moveName).join(' ') + '\n');
}
