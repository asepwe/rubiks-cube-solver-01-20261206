// Loader for the WebAssembly two-phase solver (solver.c -> solver.wasm).
// Three whole-cube rotations are prepared here as recolored facelet strings; the wasm module
// searches each rotation forward and inverse (six orientations per cube) under node-counted
// budgets. Phase A gives every orientation one short sampling pass so each cube has an
// incumbent, then each orientation quick-solves ranked premove prefixes inside the wasm
// module. Phase B concentrates on one cube at a time (largest gap to its lower bound
// first): the cube's best orientation is driven through exhaustive L13 and L14 levels
// interleaved with its deep premove searches, the second orientation through L13, and the
// rest sample. Budgets count wasm search nodes, never the clock.
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const DEBUG_ON = !!process.env.RUBIK_DEBUG;
const DEBUG = DEBUG_ON ? (...a) => console.error(...a) : () => {};
const T0 = DEBUG_ON ? Date.now() : 0;
const lap = (label) => { if (DEBUG_ON) console.error(label, ((Date.now() - T0) / 1000).toFixed(2) + 's'); };

const GLOBAL_BUDGET = parseInt(process.env.RUBIK_BUDGET ?? '', 10) || 280000000;
const A_DIR = parseInt(process.env.RUBIK_ADIR ?? '', 10) || 200000;
const B_SLICE = parseInt(process.env.RUBIK_BSLICE ?? '', 10) || 2000000;
const PREMOVE_ON = process.env.RUBIK_PREMOVE !== '0';
const CONC_ON = process.env.RUBIK_CONC !== '0';
const PQ_DIR = parseInt(process.env.RUBIK_PQ ?? '', 10) || 250000;
const CUBE_SLICE = parseInt(process.env.RUBIK_CSLICE ?? '', 10) || 10000000;
const SUB_SLICE = parseInt(process.env.RUBIK_SUBSLICE ?? '', 10) || 2000000;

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
  const CFG = { LEVELCAP: 0, NOISE: 1, ORDER: 2, P2ORDER: 3, PRUNE: 4, FT: 5, LVL: 6, P2SUBCAP: 7, MITMDEPTH: 8, EPOFF: 9, EDGE: 10, FE: 11, SCORE: 12, PDB: 13, TOTAL: 14, LOOK: 15, PMMAX: 16, PQCAP: 17, PDEEPN: 18 };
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
  const cube = { id, bestLen: 99, best: null, globalLB: 0, slotIdx: [], bestVia: 0, served: 0, altDeep: false, exhausted: false };
  for (let axis = 0; axis < 3; axis++) {
    const slot = slots.length;
    const rotated = axis === 0 ? text : rotateFacelets(text, axis);
    const bytes = new TextEncoder().encode(rotated);
    mem().set(bytes, W.inPtr());
    W.setCube(slot);
    const s = { slot, cube, axis, lbMin: W.getLBMin(slot), lbMax: W.getLBMax(slot), nodes: 0, dirNodes: [0, 0], pmNodes: [0, 0], stalled: [-1, -1] };
    slots.push(s);
    cube.slotIdx.push(slot);
    if (s.lbMax > cube.globalLB) cube.globalLB = s.lbMax;
  }
  cubes.push(cube);
}
lap('parsed');

let usedNodes = 0;
const T_SEARCH0 = DEBUG_ON ? Date.now() : 0;
function absorbBest(s, len) {
  const cube = s.cube;
  if (len >= 0 && len < cube.bestLen) {
    const fb = ROT[s.axis].faceBack;
    const raw = mem().slice(W.outPtr(), W.outPtr() + len);
    cube.best = Array.from(raw, (m) => fb[(m / 3) | 0] * 3 + (m % 3));
    cube.bestLen = len;
    cube.bestVia = W.improveInfo(s.slot);
    DEBUG('improve', cube.id, len, 'via pm' + ((cube.bestVia / 100) | 0) + ' L' + (cube.bestVia % 100), 'used', usedNodes);
    return true;
  }
  return false;
}
function runDirBudget(s, di, budget) {
  const len = W.solveDir(s.slot, di, budget, s.cube.bestLen);
  const dn = W.dirNodes(s.slot, di);
  usedNodes += dn - s.dirNodes[di];
  s.dirNodes[di] = dn;
  s.nodes = s.dirNodes[0] + s.dirNodes[1];
  return absorbBest(s, len);
}
function runPremoveQuick(s, di, budget) {
  const len = W.premoveQuick(s.slot, di, budget, s.cube.bestLen);
  const pn = W.pmStat(s.slot, di, 3);
  usedNodes += pn - s.pmNodes[di];
  s.pmNodes[di] = pn;
  return absorbBest(s, len);
}
function runPremoveDeep(s, di, budget) {
  const len = W.premoveDeep(s.slot, di, budget, s.cube.bestLen);
  const pn = W.pmStat(s.slot, di, 3);
  usedNodes += pn - s.pmNodes[di];
  s.pmNodes[di] = pn;
  return absorbBest(s, len);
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

// Phase A2: premove quick-solves. Each orientation ranks its canonical prefixes inside the
// wasm module and dives the shortest phase-1 levels of the best premoved cubes, keeping
// twenty deep premove searches for phase B.
if (PREMOVE_ON) {
  for (const s of slots) for (let di = 0; di < 2; di++) {
    if (s.cube.bestLen <= s.cube.globalLB) continue;
    runPremoveQuick(s, di, Math.min(PQ_DIR, Math.max(0, GLOBAL_BUDGET - usedNodes)));
  }
}
lap('phase A2 used=' + usedNodes);
if (process.env.RUBIK_TOTALB) W.setCfg(14, 1);

// Phase B (concentrated): serve one cube at a time in 10M-node slices, largest gap to
// the lower bound first. Inside a cube, orientations rank by best length found, then by
// endpoint yield. The top orientation finishes L13 then L14 exhaustively, interleaved
// with its deep premove searches; the second finishes L13; the rest sample. Cubes whose
// concentration tasks are finished drop to a sampling tier that rotates by gap.
function rankDirs(cube) {
  const rows = [];
  for (const i of cube.slotIdx) for (let di = 0; di < 2; di++) {
    rows.push({ s: slots[i], di, bf: W.dirBestFound(i, di), mb: W.dirMinBound(i, di), ep: W.dirEndpoints(i, di), dn: slots[i].dirNodes[di], lb: W.getDirLB(i, di) });
  }
  if (process.env.RUBIK_RANK === '1') rows.sort((a, b) => (a.bf - b.bf) || (a.mb - b.mb) || (b.ep - a.ep) || (a.dn - b.dn));
  else if (process.env.RUBIK_RANK === '2') rows.sort((a, b) => (a.mb - b.mb) || (b.ep - a.ep) || (a.bf - b.bf) || (a.dn - b.dn));
  else rows.sort((a, b) => (a.mb - b.mb) || (a.bf - b.bf) || (b.ep - a.ep) || (a.dn - b.dn));
  return rows;
}
const DEEPFOCUS = process.env.RUBIK_DEEPFOCUS === undefined ? 3 : parseInt(process.env.RUBIK_DEEPFOCUS, 10);
function deep11Done(r) {
  if (!PREMOVE_ON || !r) return true;
  const deepN = W.pmStat(r.s.slot, r.di, 5);
  if (deepN === 0) return true;
  return W.pmStat(r.s.slot, r.di, 11) >= deepN || !!W.pmStat(r.s.slot, r.di, 4);
}
function deep12Done(r) {
  if (!PREMOVE_ON || !r) return true;
  const deepN = W.pmStat(r.s.slot, r.di, 5);
  if (deepN === 0) return true;
  return W.pmStat(r.s.slot, r.di, 10) >= Math.min(deepN, DEEPFOCUS) || !!W.pmStat(r.s.slot, r.di, 4);
}
function cubeMinBound(cube) {
  let mb = 99;
  for (const i of cube.slotIdx) for (let di = 0; di < 2; di++) { const v = W.dirMinBound(i, di); if (v < mb) mb = v; }
  return mb;
}
function l13Done(row) { return W.dirProven(row.s.slot, row.di) || !!W.levelStat(row.s.slot, row.di, 13, 0); }
function l14Done(row) { return W.dirProven(row.s.slot, row.di) || !!W.levelStat(row.s.slot, row.di, 14, 0); }
// Estimated L13 tree size from the completed L12 tree (level trees grow about 12x),
// or from the completed L11 tree (about 144x); Infinity while both are incomplete.
function estL13(row) {
  if (W.levelStat(row.s.slot, row.di, 12, 0)) return W.levelStat(row.s.slot, row.di, 12, 1) * 12;
  if (W.levelStat(row.s.slot, row.di, 11, 0)) return W.levelStat(row.s.slot, row.di, 11, 1) * 144;
  return Infinity;
}
function b1Pending(r) {
  for (let k = 0; k < r.length; k++) if (!l13Done(r[k]) && (k < 2 || r[k].mb <= 15 || r[k].ep >= 250 || estL13(r[k]) <= 6000000)) return r[k];
  return null;
}
function b2Pending(r) {
  for (const row of r) if (l13Done(row) && !l14Done(row) && W.levelStat(row.s.slot, row.di, 13, 1) <= 3500000) return row;
  return null;
}
function concTier(cube) {
  const r = rankDirs(cube);
  // L13 completions for cubes still at 19+ come first: they need a phase-2 tail of 5
  // or less, while an 18-cube needs 4 or less from the same trees, so the 19-cubes'
  // completions pay off more often per node.
  if (b1Pending(r)) return cube.bestLen >= 19 ? 1 : 2;
  if (b2Pending(r) || (r[0] && !deep12Done(r[0])) || (r[0] && !l14Done(r[0]))) return 3;
  return 4;
}
function epYield(cube) {
  const r = rankDirs(cube);
  return r[0] ? Math.min(r[0].ep, 2000) : 0;
}
function serveCube(cube, sliceBudget) {
  const end = usedNodes + sliceBudget;
  while (usedNodes < end && cube.bestLen > cube.globalLB) {
    const before = usedNodes;
    const sub = Math.min(SUB_SLICE, end - usedNodes);
    const r = rankDirs(cube);
    const r1 = r[0], r2 = r[1];
    const r1L14 = r1 && l14Done(r1);
    const b1 = b1Pending(r);
    const b2 = b1 ? null : b2Pending(r);
    if (b1) {
      // L13 sweep: the top two orientations always complete L13; cheaper orientations
      // (small estimated L13 tree) complete it too, since their L14 trees stay small
      // enough to finish later.
      runDirBudget(b1.s, b1.di, sub);
    } else if (b2) {
      // L14 completion where the L13 tree was small: exhaustive L14 in the best
      // orientation costs 180-260M nodes, but a small-tree orientation finishes its
      // L14 for roughly twelve times its L13 size.
      runDirBudget(b2.s, b2.di, sub);
    } else if (r1 && !deep12Done(r1)) {
      // Deep premove searches finish their level 12 before the parent L14 drive: their
      // trees are far smaller and reach endpoints the parent dist1 prune excludes.
      runPremoveDeep(r1.s, r1.di, sub);
    } else if (r1 && !r1L14) {
      cube.subCount = (cube.subCount || 0) + 1;
      if (PREMOVE_ON && cube.subCount % 3 === 0 && !W.pmStat(r1.s.slot, r1.di, 4)) runPremoveDeep(r1.s, r1.di, sub);
      else runDirBudget(r1.s, r1.di, sub);
    } else if (r2 && !deep12Done(r2)) {
      runPremoveDeep(r2.s, r2.di, sub);
    } else {
      // Sampling tier: rotate slices by gap value, alternating deep premove work.
      let pick = null, pickDi = 0, pickScore = 0;
      for (const row of r) {
        const s = row.s, di = row.di;
        if (W.dirProven(s.slot, di)) continue;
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
      if (!pick) { cube.exhausted = true; break; }
      if (PREMOVE_ON && cube.altDeep && !W.pmStat(pick.slot, pickDi, 4)) {
        runPremoveDeep(pick, pickDi, sub);
      } else {
        const dnBefore = pick.dirNodes[pickDi];
        runDirBudget(pick, pickDi, sub);
        if (pick.dirNodes[pickDi] === dnBefore) pick.stalled[pickDi] = cube.bestLen;
      }
      cube.altDeep = !cube.altDeep;
    }
    if (usedNodes === before) { cube.exhausted = true; break; }
  }
  cube.served++;
}
if (CONC_ON) {
  while (usedNodes < GLOBAL_BUDGET) {
    let pickCube = null, pickScore = -1;
    for (const cube of cubes) {
      if (cube.bestLen <= cube.globalLB || cube.exhausted) continue;
      const tier = concTier(cube);
      const gap = cube.bestLen - cube.globalLB;
      const len = cube.bestLen;
      // Strict round-robin inside a tier (served count dominates), marginal score value
      // of one saved move breaks ties: every tier-1 cube progresses its L13/L14 instead
      // of the highest-value cube hogging the budget.
      // Tier 1 (L13 completions) round-robins strictly; tier 2 (L14 drive) favors cubes
      // whose best orientation yielded the most L13 endpoints, since low phase-2
      // endpoints cluster where endpoint yield is high.
      const score = (tier === 1 ? 15000000 : tier === 2 ? 10000000 : tier === 3 ? 5000000 : 0) - cube.served * 10000 + (gap * gap * 100000) / (len * len * len) + (tier === 3 ? epYield(cube) * 30 : tier <= 2 ? epYield(cube) * 10 + len * 20000 : 0);
      if (score > pickScore) { pickScore = score; pickCube = cube; }
    }
    if (!pickCube) break;
    serveCube(pickCube, Math.min(CUBE_SLICE, GLOBAL_BUDGET - usedNodes));
  }
} else {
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
    if (PREMOVE_ON && !W.pmStat(pick.slot, pickDi, 4) && usedNodes < GLOBAL_BUDGET) {
      runPremoveDeep(pick, pickDi, Math.min(B_SLICE, GLOBAL_BUDGET - usedNodes));
    }
  }
}
}
for (const cube of cubes) {
  if (process.env.RUBIK_DIRS) {
    for (const row of rankDirs(cube)) DEBUG(' dir', cube.id, 'slot' + row.s.slot + 'd' + row.di, 'lb' + row.lb, 'mb' + row.mb, 'bf' + row.bf, 'ep' + row.ep, 'dn' + row.dn, 'l12n' + W.levelStat(row.s.slot, row.di, 12, 1), 'l13n' + W.levelStat(row.s.slot, row.di, 13, 1), 'l13d' + W.levelStat(row.s.slot, row.di, 13, 0));
  }
  DEBUG(cube.id, 'best', cube.bestLen, 'lb', cube.globalLB, 'minb', cubeMinBound(cube), 'via pm' + ((cube.bestVia / 100) | 0) + ' L' + (cube.bestVia % 100),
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
  let cand = 0, quick = 0, qimp = 0, qfound = 0, pnodes = 0, bestQt = 99;
  for (const s of slots) for (let di = 0; di < 2; di++) {
    cand += W.pmStat(s.slot, di, 0); quick += W.pmStat(s.slot, di, 1);
    qimp += W.pmStat(s.slot, di, 2); pnodes += W.pmStat(s.slot, di, 3);
    qfound += W.pmStat(s.slot, di, 8);
    const bq = W.pmStat(s.slot, di, 9); if (bq < bestQt) bestQt = bq;
  }
  DEBUG('premove cand', cand, 'quick', quick, 'quickImp', qimp, 'quickFound', qfound, 'bestQt', bestQt, 'pmNodes', pnodes, 'nodesPerQuick', quick ? Math.round(pnodes / quick) : 0);
}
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
