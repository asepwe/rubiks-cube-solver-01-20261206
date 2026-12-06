// Loader for the WebAssembly two-phase solver (solver.c -> solver.wasm).
// Three whole-cube rotations are prepared here as recolored facelet strings; the wasm module
// searches each rotation forward and inverse (six orientations per cube) under node-counted
// budgets. Phase A gives every orientation one short sampling pass so each cube has an
// incumbent; phase B rotates 2M-node slices to the (cube, orientation) with the largest gap
// to its lower bound, weighted by the marginal score value of one move. Budgets count wasm
// search nodes, never the clock.
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const DEBUG_ON = !!process.env.RUBIK_DEBUG;
const DEBUG = DEBUG_ON ? (...a) => console.error(...a) : () => {};
const T0 = DEBUG_ON ? Date.now() : 0;
const lap = (label) => { if (DEBUG_ON) console.error(label, ((Date.now() - T0) / 1000).toFixed(2) + 's'); };

const GLOBAL_BUDGET = parseInt(process.env.RUBIK_BUDGET ?? '', 10) || 90000000;
const A_DIR = parseInt(process.env.RUBIK_ADIR ?? '', 10) || 200000;
const B_SLICE = parseInt(process.env.RUBIK_BSLICE ?? '', 10) || 2000000;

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
{
  const CFG = { LEVELCAP: 0, NOISE: 1, ORDER: 2, P2ORDER: 3, PRUNE: 4, FT: 5, LVL: 6, P2SUBCAP: 7, MITMDEPTH: 8, EPOFF: 9, EDGE: 10, FE: 11, SCORE: 12, PDB: 13, TOTAL: 14, LOOK: 15 };
  for (const [name, idx] of Object.entries(CFG)) {
    const v = parseInt(process.env['RUBIK_' + name] ?? '', 10);
    if (!Number.isNaN(v)) W.setCfg(idx, v);
  }
}
W.initCornerPDB();
lap('corner PDB');
W.initEdgePDB();
lap('edge PDB');
const mitmCount = W.initMitm();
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
    const s = { slot, cube, axis, lbMin: W.getLBMin(slot), lbMax: W.getLBMax(slot), nodes: 0, dirNodes: [0, 0], stalled: [-1, -1] };
    slots.push(s);
    cube.slotIdx.push(slot);
    if (s.lbMax > cube.globalLB) cube.globalLB = s.lbMax;
  }
  cubes.push(cube);
}
lap('parsed');

let usedNodes = 0;
const T_SEARCH0 = DEBUG_ON ? Date.now() : 0;
function runDirBudget(s, di, budget) {
  const cube = s.cube;
  const len = W.solveDir(s.slot, di, budget, cube.bestLen);
  const dn = W.dirNodes(s.slot, di);
  usedNodes += dn - s.dirNodes[di];
  s.dirNodes[di] = dn;
  s.nodes = s.dirNodes[0] + s.dirNodes[1];
  if (len >= 0 && len < cube.bestLen) {
    const fb = ROT[s.axis].faceBack;
    const raw = mem().slice(W.outPtr(), W.outPtr() + len);
    cube.best = Array.from(raw, (m) => fb[(m / 3) | 0] * 3 + (m % 3));
    cube.bestLen = len;
    DEBUG('improve', cube.id, len, 'used', usedNodes);
    return true;
  }
  return false;
}

// Phase A: one short sampling pass per orientation (cube x rotation x direction).
{
  for (const s of slots) for (let di = 0; di < 2; di++) runDirBudget(s, di, A_DIR);
  for (const cube of cubes) {
    if (cube.best !== null || process.env.RUBIK_NOFB) continue;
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
if (process.env.RUBIK_TOTALB) W.setCfg(14, 1);

// Phase B1: drive the most promising orientation of each cube to a completed L13 level
// (exhaustive L13 is where the first improvement below the phase-A incumbent lives).
// Promise is the orientation's smallest endpoint bound seen so far.
{
  const B1_BUDGET = Math.floor(GLOBAL_BUDGET * (parseFloat(process.env.RUBIK_B1FRAC ?? '') || 0.65));
  const B1_SLICE = parseInt(process.env.RUBIK_B1SLICE ?? '', 10) || 3000000;
  while (usedNodes < B1_BUDGET) {
    let allDone = true;
    for (const cube of cubes) {
      if (cube.bestLen <= cube.globalLB) continue;
      let cubeDone = false;
      for (const i of cube.slotIdx) for (let di = 0; di < 2; di++) if (W.levelStat(i, di, 13, 0) || W.dirProven(i, di)) cubeDone = true;
      if (!cubeDone) { allDone = false; break; }
    }
    if (allDone) break;
    let pick = null, pickDi = 0, pickScore = 0;
    for (const s of slots) {
      const cube = s.cube;
      if (cube.bestLen <= cube.globalLB) continue;
      for (let di = 0; di < 2; di++) {
        if (W.dirProven(s.slot, di)) continue;
        if (W.levelStat(s.slot, di, 13, 0)) continue;
        if (s.stalled[di] === cube.bestLen) continue;
        const gap = cube.bestLen - W.getDirLB(s.slot, di);
        if (gap <= 0) continue;
        let score = (gap * gap) / (cube.bestLen * cube.bestLen * cube.bestLen);
        const mb = W.dirMinBound(s.slot, di);
        score *= 1 + Math.max(0, cube.bestLen - mb) * 2;
        score /= 1 + s.dirNodes[di] / 12000000;
        if (score > pickScore) { pickScore = score; pick = s; pickDi = di; }
      }
    }
    if (!pick) break;
    const before = pick.dirNodes[pickDi];
    runDirBudget(pick, pickDi, Math.min(B1_SLICE, B1_BUDGET - usedNodes));
    if (pick.dirNodes[pickDi] === before) pick.stalled[pickDi] = pick.cube.bestLen;
  }
  for (const s of slots) s.stalled = [-1, -1];
}
lap('phase B1 used=' + usedNodes);

// Phase B2: concentrate on each cube's champion orientation (L13 completed, smallest
// endpoint bound) until its L14 level completes; only then spread to other orientations.
// Within the eligible set, slices rotate by gap to the lower bound, weighted by the
// marginal score value of one move at the cube's current length.
{
  const CHAMP = process.env.RUBIK_CHAMP === '1';
  const championOf = (cube) => {
    let best = null;
    for (const i of cube.slotIdx) for (let di = 0; di < 2; di++) {
      if (W.dirProven(i, di)) continue;
      const done13 = W.levelStat(i, di, 13, 0) ? 0 : 1;
      const mb = W.dirMinBound(i, di);
      const key = done13 * 1000 + mb;
      if (!best || key < best.key) best = { slot: i, di, key };
    }
    return best;
  };
  while (usedNodes < GLOBAL_BUDGET) {
    let pick = null, pickDi = 0, pickScore = 0;
    for (const s of slots) {
      const cube = s.cube;
      if (cube.bestLen <= cube.globalLB) continue;
      const champ = CHAMP ? championOf(cube) : null;
      const champL14Done = champ ? !!W.levelStat(champ.slot, champ.di, 14, 0) : true;
      for (let di = 0; di < 2; di++) {
        if (W.dirProven(s.slot, di)) continue;
        if (CHAMP && !champL14Done && !(champ && champ.slot === s.slot && champ.di === di)) continue;
        if (s.stalled[di] === cube.bestLen) continue;
        const gap = cube.bestLen - W.getDirLB(s.slot, di);
        if (gap <= 0) continue;
        let score = (gap * gap) / (cube.bestLen * cube.bestLen * cube.bestLen);
        score /= 1 + s.dirNodes[di] / 8000000;
        if (W.dirBestFound(s.slot, di) === cube.bestLen) score *= 1.5;
        const mb = W.dirMinBound(s.slot, di);
        if (mb < cube.bestLen) score *= 1 + (cube.bestLen - mb);
        if (score > pickScore) { pickScore = score; pick = s; pickDi = di; }
      }
    }
    if (!pick) break;
    const before = pick.dirNodes[pickDi];
    runDirBudget(pick, pickDi, Math.min(B_SLICE, GLOBAL_BUDGET - usedNodes));
    if (pick.dirNodes[pickDi] === before) pick.stalled[pickDi] = pick.cube.bestLen;
  }
}
for (const cube of cubes) {
  DEBUG(cube.id, 'best', cube.bestLen, 'lb', cube.globalLB,
    'dirNodes', cube.slotIdx.map((i) => slots[i].dirNodes.join('/')).join(','),
    'endpoints', cube.slotIdx.map((i) => W.statEndpoints(i)).join(','),
    'proven', cube.slotIdx.map((i) => W.dirProven(i, 0) + '' + W.dirProven(i, 1)).join(','));
  if (process.env.RUBIK_LEVELS) {
    for (const i of cube.slotIdx) for (let di = 0; di < 2; di++) {
      const rows = [];
      for (let L1 = 8; L1 <= 16; L1++) rows.push(L1 + ':' + W.levelStat(i, di, L1, 1) + '/' + W.levelStat(i, di, L1, 2) + (W.levelStat(i, di, L1, 0) ? 'd' : ''));
      DEBUG('levels', cube.id, 'slot' + i, 'dir' + di, rows.join(' '));
    }
  }
}
DEBUG('usedNodes', usedNodes, 'budget', GLOBAL_BUDGET, 'p1', W.statP1(0), 'p2', W.statP2(0),
  'epSeen', W.statEpSeen(0), 'p2calls', W.statP2Calls(0), 'mitm', W.statMitmHit(0) + '/' + W.statMitmLook(0), 'passes', W.statPasses(0));
if (DEBUG_ON) {
  const sec = (Date.now() - T_SEARCH0) / 1000;
  DEBUG('rates searchSec', sec.toFixed(2), 'p1/s', Math.round(W.statP1(0) / sec), 'p2/s', Math.round(W.statP2(0) / sec),
    'all/s', Math.round((W.statP1(0) + W.statP2(0)) / sec), 'ep/s', Math.round(W.statEpSeen(0) / sec), 'p2calls/s', Math.round(W.statP2Calls(0) / sec));
}
lap('search done');

for (const cube of cubes) {
  mkdirSync(join(O, cube.id), { recursive: true });
  writeFileSync(join(O, cube.id, 'solution.txt'), (cube.best ?? []).map(moveName).join(' ') + '\n');
}
