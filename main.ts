// Two-phase Rubik's Cube solver (Kociemba): phase 1 to the subgroup <U,D,R2,F2,L2,B2>, phase 2 inside it.
// Six orientations (3 rotation axes x forward/inverse). Search budgets count nodes, never the clock.
// Phase 1 nodes carry only twist/flip/slice/corner-perm coordinates plus a 12-byte edge array;
// every prune is taken against the cube's current best length, so a finished level stays finished.
// Phase 2 proves the exact optimum per endpoint with IDA* over an unrestricted meet-in-the-middle
// table, and endpoints are memoized (exact length or proven bound) in a typed-array hash.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG_ON = !!process.env.RUBIK_DEBUG;
const DEBUG = DEBUG_ON ? (...a) => console.error(...a) : () => {};
const T0 = DEBUG_ON ? Date.now() : 0;
const lap = (label) => { if (DEBUG_ON) console.error(label, ((Date.now() - T0) / 1000).toFixed(2) + 's'); };

// Local A/B knobs (unset in grading, where the defaults below are the shipped configuration).
const USE_BALLC = process.env.RUBIK_BALLC !== '0';
const USE_EDGE = process.env.RUBIK_EDGE !== '0';
const FT_CHILD = process.env.RUBIK_FT === 'child';
const USE_YIELD = process.env.RUBIK_YIELD !== '0';
const USE_PDB = process.env.RUBIK_PDB !== '0';
const BUILD_PDBCS = process.env.RUBIK_PDBCS === '1';
const USE_COMBINED = process.env.RUBIK_COMBINED !== '0';
const A_FRAC = parseFloat(process.env.RUBIK_AFRAC ?? '') || 0.15;
const MITM_D = parseInt(process.env.RUBIK_MITM ?? '', 10) || 7;
const P2_SUBCAP = parseInt(process.env.RUBIK_SUBCAP ?? '', 10) || 80000;
const GLOBAL_BUDGET = parseInt(process.env.RUBIK_BUDGET ?? '', 10) || 30000000;

// ---- cubie model ----
// Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six face turns U,R,F,D,L,B as [cp, co, ep, eo]: new[i] = old[perm[i]], orientation added.
const BASIC = [
  [[3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]],
  [[0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]],
];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(13).fill(0)); CNK[n][0] = 1; CNK[n][n] = 1; for (let k = 1; k < n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k]; }
const POP = new Uint8Array(4096);
for (let i = 1; i < 4096; i++) POP[i] = POP[i >> 1] + (i & 1);

function parseCube(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    cp[i] = CC.indexOf(s[CF[i][ori]] + s[CF[i][(ori + 1) % 3]] + s[CF[i][(ori + 2) % 3]]);
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    const j = EC.indexOf(a + b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; } else { ep[i] = EC.indexOf(b + a); eo[i] = 1; }
  }
  return { cp, co, ep, eo };
}
function invertState(st) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) cp[st.cp[i]] = i;
  for (let i = 0; i < 8; i++) co[i] = (3 - st.co[cp[i]]) % 3;
  for (let i = 0; i < 12; i++) ep[st.ep[i]] = i;
  for (let i = 0; i < 12; i++) eo[i] = st.eo[ep[i]];
  return { cp, co, ep, eo };
}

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

// ---- coordinates ----
const twistGet = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipGet = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };
function sliceGet(ep) {
  let r = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; r += CNK[i][k]; }
  return 494 - r;
}
function rankPerm(p, n) {
  let r = 0, mask = 0;
  for (let i = 0; i < n; i++) { const v = p[i]; r = r * (n - i) + (v - POP[mask & ((1 << v) - 1)]); mask |= 1 << v; }
  return r;
}
function rankLehmer(p, n, off) {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[off + j] < p[off + i]) c++; r = r * (n - i) + c; }
  return r;
}
function unrankPerm(r, n, out, off) {
  let avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let c = (r / f) | 0;
    r -= c * f;
    for (let v = 0; v < n; v++) if (avail & (1 << v)) { if (c === 0) { out[off + i] = v; avail ^= 1 << v; break; } c--; }
  }
}
const slicePermGet = (ep) => rankLehmer(ep, 4, 8);
function edge3Get(ep, start) {
  let sr = 0, k = 0;
  const seq = [0, 0, 0];
  for (let i = 0; i < 12; i++) if (ep[i] >= start && ep[i] <= start + 2) { sr += CNK[i][k + 1]; seq[k] = ep[i] - start; k++; }
  return sr * 6 + rankPerm(seq, 3);
}
function edge3Set(ep, start, v) {
  let sr = (v / 6) | 0;
  const pos = [0, 0, 0];
  for (let k = 3; k >= 1; k--) { let x = k - 1; while (CNK[x + 1][k] <= sr) x++; pos[k - 1] = x; sr -= CNK[x][k]; }
  const seq = [0, 0, 0];
  unrankPerm(v % 6, 3, seq, 0);
  let used = 0;
  for (let k = 0; k < 3; k++) { ep[pos[k]] = start + seq[k]; used |= 1 << pos[k]; }
  let c = 0;
  for (let i = 0; i < 12; i++) if (!(used & (1 << i))) { while (c >= start && c <= start + 2) c++; ep[i] = c++; }
}

// ---- move tables ----
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
const INV_MOVE = new Int8Array(18);
for (let m = 0; m < 18; m++) INV_MOVE[m] = ((m / 3) | 0) * 3 + (2 - (m % 3));
// Canonical next-move lists: never repeat a face, and of an opposite pair only one order is
// generated. last = 6 means "no previous move" and excludes nothing.
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) a.push(f * 3 + p);
  }
  NEXT1.push(a);
  NEXT2.push(MOVES2.filter((m) => { const f = (m / 3) | 0; return last === 6 || (f !== last && f !== last - 3); }));
}
const moveEp = [];
let twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove, urtoulMove, ubtodfMove;

function buildMoveTables() {
  for (let f = 0; f < 6; f++) {
    let q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    for (let p = 0; p < 3; p++) {
      const b = BASIC[f][2];
      const nq = new Array(12);
      for (let i = 0; i < 12; i++) nq[i] = q[b[i]];
      q = nq;
      moveEp.push(q);
    }
  }
  const co = new Int32Array(8), cp = new Int32Array(8);
  const eo = new Int32Array(12), ep = new Int32Array(12);
  const w1c = new Int32Array(8), w2c = new Int32Array(8), w1e = new Int32Array(12), w2e = new Int32Array(12);
  twistMove = new Uint16Array(2187 * 18);
  for (let v = 0; v < 2187; v++) {
    let x = v, s = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (s % 3)) % 3;
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][0], A = BASIC[f][1];
      w1c.set(co);
      let cur = w1c, nxt = w2c;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 8; i++) nxt[i] = (cur[P[i]] + A[i]) % 3;
        twistMove[v * 18 + f * 3 + p] = twistGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  for (let v = 0; v < 2048; v++) {
    let s = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = (v >> (10 - i)) & 1; s += eo[i]; }
    eo[11] = (2 - (s % 2)) % 2;
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2], A = BASIC[f][3];
      w1e.set(eo);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = (cur[P[i]] + A[i]) & 1;
        flipMove[v * 18 + f * 3 + p] = flipGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  for (let v = 0; v < 495; v++) {
    let r = 494 - v;
    const pos = [0, 0, 0, 0];
    for (let k = 4; k >= 1; k--) { let x = k - 1; while (CNK[x + 1][k] <= r) x++; pos[k - 1] = x; r -= CNK[x][k]; }
    let mask = 0;
    for (const x of pos) mask |= 1 << x;
    let u = 0, sl = 8;
    for (let i = 0; i < 12; i++) ep[i] = (mask & (1 << i)) ? sl++ : u++;
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2];
      w1e.set(ep);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[P[i]];
        sliceMove[v * 18 + f * 3 + p] = sliceGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  cornerMove = new Uint16Array(40320 * 18);
  for (let v = 0; v < 40320; v++) {
    unrankPerm(v, 8, cp, 0);
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][0];
      w1c.set(cp);
      let cur = w1c, nxt = w2c;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 8; i++) nxt[i] = cur[P[i]];
        cornerMove[v * 18 + f * 3 + p] = rankPerm(nxt, 8);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  edgeMove = new Uint16Array(40320 * 18);
  for (let v = 0; v < 40320; v++) {
    unrankPerm(v, 8, ep, 0);
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2];
      w1e.set(ep);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[P[i]];
        edgeMove[v * 18 + f * 3 + p] = rankLehmer(nxt, 8, 0);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  slicePermMove = new Int32Array(24 * 18);
  for (let v = 0; v < 24; v++) {
    for (let i = 0; i < 8; i++) ep[i] = i;
    unrankPerm(v, 4, ep, 8);
    for (let i = 8; i < 12; i++) ep[i] += 8;
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2];
      w1e.set(ep);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[P[i]];
        slicePermMove[v * 18 + f * 3 + p] = slicePermGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  urtoulMove = new Uint16Array(1320 * 18);
  ubtodfMove = new Uint16Array(1320 * 18);
  for (let v = 0; v < 1320; v++) {
    edge3Set(ep, 0, v);
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2];
      w1e.set(ep);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[P[i]];
        urtoulMove[v * 18 + f * 3 + p] = edge3Get(nxt, 0);
        const t = cur; cur = nxt; nxt = t;
      }
    }
    edge3Set(ep, 3, v);
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][2];
      w1e.set(ep);
      let cur = w1e, nxt = w2e;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[P[i]];
        ubtodfMove[v * 18 + f * 3 + p] = edge3Get(nxt, 3);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
}

// ---- pruning tables (BFS over coordinate pairs) ----
function bfsPair(TA, A, TB, B, sa, sb, moves, maxD = 99) {
  const dist = new Uint8Array(A * B).fill(255);
  const TAB = new Int32Array(A * 18);
  for (let i = 0; i < A * 18; i++) TAB[i] = TA[i] * B;
  const q = new Int32Array(A * B), aux = new Int32Array(A * B), auxA = new Int32Array(A * B);
  const counts = new Int32Array(A), starts = new Int32Array(A);
  let head = 0, tail = 0;
  dist[sa * B + sb] = 0;
  q[tail++] = sa * B + sb;
  const nm = moves.length;
  let d = 0;
  while (head < tail && d < maxD) {
    const levelEnd = tail;
    d++;
    // Group the frontier by first coordinate so transition rows and dist rows stay cache-resident.
    counts.fill(0);
    for (let i = head; i < levelEnd; i++) counts[(q[i] / B) | 0]++;
    let off = 0;
    for (let a = 0; a < A; a++) { starts[a] = off; off += counts[a]; counts[a] = starts[a]; }
    for (let i = head; i < levelEnd; i++) {
      const s = q[i];
      const a = (s / B) | 0;
      const pos = counts[a]++;
      aux[pos] = s;
      auxA[pos] = a;
    }
    const len = levelEnd - head;
    for (let i = 0; i < len; i++) {
      const s = aux[i], a = auxA[i];
      const ba = a * 18, bb = (s - a * B) * 18;
      for (let j = 0; j < nm; j++) {
        const m = moves[j];
        const t = TAB[ba + m] + TB[bb + m];
        if (dist[t] === 255) { dist[t] = d; q[tail++] = t; }
      }
    }
    head = levelEnd;
  }
  if (d >= maxD) for (let s = 0; s < A * B; s++) if (dist[s] === 255) dist[s] = maxD + 1;
  return dist;
}
function bfsSingle(T, size, moves) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  const nm = moves.length;
  let d = 0;
  while (head < tail) {
    const levelEnd = tail;
    d++;
    while (head < levelEnd) {
      const s = q[head++];
      const bs = s * 18;
      for (let i = 0; i < nm; i++) {
        const t = T[bs + moves[i]];
        if (dist[t] === 255) { dist[t] = d; q[tail++] = t; }
      }
    }
  }
  return dist;
}
// Multi-source relaxation: f[s] = min over seeded states e of (moves(s,e) + seed[e]), computed
// by bucket BFS over the pair-coordinate graph. With G1 edge-coordinate pairs seeded by their
// phase-2 distance, total >= d + f[state] for any node at depth d.
function relaxPair(f, TA, A, TB, B) {
  const buckets = [];
  for (let s = 0; s < A * B; s++) { const d = f[s]; if (d !== 255) (buckets[d] ??= []).push(s); }
  for (let d = 0; d < buckets.length; d++) {
    const bucket = buckets[d];
    if (!bucket) continue;
    for (let bi = 0; bi < bucket.length; bi++) {
      const s = bucket[bi];
      if (f[s] !== d) continue;
      const a = (s / B) | 0, b = s - a * B;
      const ba = a * 18, bb = b * 18;
      for (let m = 0; m < 18; m++) {
        const t = TA[ba + m] * B + TB[bb + m];
        if (f[t] > d + 1) { f[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
      }
    }
  }
  return f;
}
// ballC[r][cp] = smallest phase-2 corner distance over all corner perms within r arbitrary moves
// of cp. An endpoint rem moves away therefore needs phase 2 >= ballC[rem][cp], so a level-L1
// node has total >= L1 + ballC[rem][cp].
function ballMinSingle(T, size, base, R) {
  const out = [base];
  let g = base;
  for (let r = 1; r <= R; r++) {
    const gn = new Uint8Array(size);
    let mx = 0;
    for (let s = 0; s < size; s++) {
      let mn = g[s];
      const bs = s * 18;
      for (let m = 0; m < 18; m++) { const v = g[T[bs + m]]; if (v < mn) mn = v; }
      gn[s] = mn;
      if (mn > mx) mx = mn;
    }
    out.push(gn);
    g = gn;
    if (mx === 0) { for (let k = r + 1; k <= R; k++) out.push(gn); break; }
  }
  return out;
}

let twistSlice, flipSlice, flipTwist, cornerDistAll, cornerSlice, edgeSlice, cornerSliceMin, ballC, lvlBound;
let ballE3, ballE3u2, fE, tsMovePrun, fsMovePrun, cornerBoundMove, edgeBoundMove, edgeBoundMove2;
let pdbCS, pdbSU1, pdbSU2;
function buildPruning() {
  twistSlice = bfsPair(twistMove, 2187, sliceMove, 495, 0, 0, ALL18);
  flipSlice = bfsPair(flipMove, 2048, sliceMove, 495, 0, 0, ALL18);
  lap('p1 small');
  flipTwist = bfsPair(twistMove, 2187, flipMove, 2048, 0, 0, ALL18, 12);
  lap('flipTwist');
  cornerDistAll = bfsSingle(cornerMove, 40320, ALL18);
  cornerSlice = bfsPair(cornerMove, 40320, slicePermMove, 24, 0, 0, MOVES2);
  edgeSlice = bfsPair(edgeMove, 40320, slicePermMove, 24, 0, 0, MOVES2);
  lap('phase2 pruning');
  cornerSliceMin = new Uint8Array(40320);
  for (let cp = 0; cp < 40320; cp++) {
    let mn = 255;
    for (let sp = 0; sp < 24; sp++) { const v = cornerSlice[cp * 24 + sp]; if (v < mn) mn = v; }
    cornerSliceMin[cp] = mn;
  }
  ballC = ballMinSingle(cornerMove, 40320, cornerSliceMin, 16);
  // lvlBound[rem][cp] lower-bounds (total - L1) for a level-L1 node rem moves from its endpoint:
  // max(ballC[rem][cp], cornerDistAll[cp] - rem). One lookup serves prune and ordering estimate.
  lvlBound = [];
  for (let rem = 0; rem <= 16; rem++) {
    const row = new Uint8Array(40320);
    for (let cp = 0; cp < 40320; cp++) {
      const bc = USE_BALLC ? ballC[rem][cp] : 0;
      const cd = cornerDistAll[cp] - rem;
      row[cp] = bc > cd ? bc : (cd > 0 ? cd : 0);
    }
    lvlBound.push(row);
  }
  lap('ballC');
  // Edge ball bound: dist2e6 is the phase-2 distance of the two UD edge triples; ballE3[r][u1]
  // lower-bounds the phase-2 length of any endpoint r moves from u1 (min over the other triple).
  const dist2e6 = bfsPair(urtoulMove, 1320, ubtodfMove, 1320, 0, 114, MOVES2);
  const edge3Min = new Uint8Array(1320);
  for (let u1 = 0; u1 < 1320; u1++) {
    let mn = 255;
    for (let u2 = 0; u2 < 1320; u2++) { const v = dist2e6[u1 * 1320 + u2]; if (v < mn) mn = v; }
    edge3Min[u1] = mn;
  }
  ballE3 = ballMinSingle(urtoulMove, 1320, edge3Min, 16);
  const edge3Min2 = new Uint8Array(1320);
  for (let u2 = 0; u2 < 1320; u2++) {
    let mn = 255;
    for (let u1 = 0; u1 < 1320; u1++) { const v = dist2e6[u1 * 1320 + u2]; if (v < mn) mn = v; }
    edge3Min2[u2] = mn;
  }
  ballE3u2 = ballMinSingle(ubtodfMove, 1320, edge3Min2, 16);
  // fE: seed only (u1,u2) pairs that a G1 state can have (tracked edges in UD positions).
  const epScratchB = new Int32Array(12);
  const u1G1 = new Uint8Array(1320), u2G1 = new Uint8Array(1320);
  for (let v = 0; v < 1320; v++) {
    edge3Set(epScratchB, 0, v);
    u1G1[v] = 1;
    for (let i = 8; i < 12; i++) if (epScratchB[i] <= 2) u1G1[v] = 0;
    edge3Set(epScratchB, 3, v);
    u2G1[v] = 1;
    for (let i = 8; i < 12; i++) if (epScratchB[i] >= 3 && epScratchB[i] <= 5) u2G1[v] = 0;
  }
  fE = new Uint8Array(1320 * 1320).fill(255);
  for (let u1 = 0; u1 < 1320; u1++) if (u1G1[u1]) for (let u2 = 0; u2 < 1320; u2++) if (u2G1[u2]) fE[u1 * 1320 + u2] = dist2e6[u1 * 1320 + u2];
  relaxPair(fE, urtoulMove, 1320, ubtodfMove, 1320);
  lap('ballE3');
  // Combined per-node-row tables: for a fixed node, the 18 move entries sit in one cache line.
  tsMovePrun = new Uint8Array(2187 * 495 * 18);
  for (let t = 0; t < 2187; t++) for (let sl = 0; sl < 495; sl++) {
    const base = (t * 495 + sl) * 18;
    for (let m = 0; m < 18; m++) tsMovePrun[base + m] = twistSlice[twistMove[t * 18 + m] * 495 + sliceMove[sl * 18 + m]];
  }
  fsMovePrun = new Uint8Array(2048 * 495 * 18);
  for (let f = 0; f < 2048; f++) for (let sl = 0; sl < 495; sl++) {
    const base = (f * 495 + sl) * 18;
    for (let m = 0; m < 18; m++) fsMovePrun[base + m] = flipSlice[flipMove[f * 18 + m] * 495 + sliceMove[sl * 18 + m]];
  }
  cornerBoundMove = new Uint8Array(17 * 40320 * 18);
  for (let rem = 0; rem <= 16; rem++) for (let cp = 0; cp < 40320; cp++) {
    const base = (rem * 40320 + cp) * 18;
    for (let m = 0; m < 18; m++) cornerBoundMove[base + m] = lvlBound[rem][cornerMove[cp * 18 + m]];
  }
  edgeBoundMove = new Uint8Array(17 * 1320 * 18);
  for (let rem = 0; rem <= 16; rem++) for (let u1 = 0; u1 < 1320; u1++) {
    const base = (rem * 1320 + u1) * 18;
    for (let m = 0; m < 18; m++) edgeBoundMove[base + m] = ballE3[rem][urtoulMove[u1 * 18 + m]];
  }
  edgeBoundMove2 = new Uint8Array(17 * 1320 * 18);
  for (let rem = 0; rem <= 16; rem++) for (let u2 = 0; u2 < 1320; u2++) {
    const base = (rem * 1320 + u2) * 18;
    for (let m = 0; m < 18; m++) edgeBoundMove2[base + m] = ballE3u2[rem][ubtodfMove[u2 * 18 + m]];
  }
  lap('combined tables');
  // Pattern databases over (coordinate, slice): pdbCS[cp][slice] = min over G1 endpoints of
  // (coordinate moves to the endpoint + its corner phase-2 distance). Total >= d + pdbCS.
  pdbCS = BUILD_PDBCS ? new Uint8Array(40320 * 495).fill(255) : null;
  if (BUILD_PDBCS) {
    const TAB = new Int32Array(40320 * 18);
    for (let i = 0; i < 40320 * 18; i++) TAB[i] = cornerMove[i] * 495;
    const buckets = [];
    for (let cp = 0; cp < 40320; cp++) {
      const v = cornerSliceMin[cp];
      pdbCS[cp * 495] = v;
      (buckets[v] ??= []).push(cp * 495);
    }
    for (let d = 0; d < buckets.length; d++) {
      const bucket = buckets[d];
      if (!bucket) continue;
      for (let bi = 0; bi < bucket.length; bi++) {
        const st = bucket[bi];
        if (pdbCS[st] !== d) continue;
        const cp = (st / 495) | 0, sl = st - cp * 495;
        const ba = cp * 18, bb = sl * 18;
        for (let m = 0; m < 18; m++) {
          const t = TAB[ba + m] + sliceMove[bb + m];
          if (pdbCS[t] > d + 1) { pdbCS[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
        }
      }
    }
  }
  lap('pdbCS');
  const buildSlicePdb = (TM, seedMin) => {
    const pdb = new Uint8Array(495 * 1320).fill(255);
    const TAB = new Int32Array(495 * 18);
    for (let i = 0; i < 495 * 18; i++) TAB[i] = sliceMove[i] * 1320;
    const buckets = [];
    for (let u = 0; u < 1320; u++) {
      const v = seedMin[u];
      pdb[u] = v;
      (buckets[v] ??= []).push(u);
    }
    for (let d = 0; d < buckets.length; d++) {
      const bucket = buckets[d];
      if (!bucket) continue;
      for (let bi = 0; bi < bucket.length; bi++) {
        const st = bucket[bi];
        if (pdb[st] !== d) continue;
        const sl = (st / 1320) | 0, u = st - sl * 1320;
        const ba = sl * 18, bb = u * 18;
        for (let m = 0; m < 18; m++) {
          const t = TAB[ba + m] + TM[bb + m];
          if (pdb[t] > d + 1) { pdb[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
        }
      }
    }
    return pdb;
  };
  pdbSU1 = buildSlicePdb(urtoulMove, edge3Min);
  pdbSU2 = buildSlicePdb(ubtodfMove, edge3Min2);
  lap('pdbSU');
}

// ---- phase-2 meet-in-the-middle: BFS from solved over all phase-2 moves to depth MITM_D ----
// No last-move restriction in the BFS, so stored lengths are exact phase-2 distances and stored
// sequences are shortest paths (no same-face neighbours). A finish is only accepted when its first
// move's face differs from the DFS path's last face, which keeps every junction merge-free and the
// IDA* optimum exact. Packed solving sequence: v = len * 32^len + sum((seq[i]+1) * 32^i).
let mitmKeys, mitmSp, mitmVals, mitmMask, mitmCount = 0;
const POW32 = [1, 32, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368, 1099511627776, 35184372088832];
function buildMitm() {
  const CAP = MITM_D >= 8 ? 1 << 24 : 1 << 22;
  mitmMask = CAP - 1;
  mitmKeys = new Uint32Array(CAP).fill(4294967295);
  mitmSp = new Uint8Array(CAP);
  mitmVals = new Float64Array(CAP);
  const keys = mitmKeys, sps = mitmSp, vals = mitmVals, mask = mitmMask;
  const insert = (keyCE, sp, val) => {
    let s = (Math.imul(keyCE, 2654435761) ^ Math.imul(sp + 1, 40503)) & mask;
    for (;;) {
      const k = keys[s];
      if (k === 4294967295) { keys[s] = keyCE; sps[s] = sp; vals[s] = val; mitmCount++; return true; }
      if (k === keyCE && sps[s] === sp) return false;
      s = (s + 1) & mask;
    }
  };
  let cap = 1 << 16;
  let fCp = new Int32Array(cap), fEp = new Int32Array(cap), fSp = new Uint8Array(cap), fVal = new Float64Array(cap);
  let nCp = new Int32Array(cap), nEp = new Int32Array(cap), nSp = new Uint8Array(cap), nVal = new Float64Array(cap);
  let fn = 1;
  fCp[0] = 0; fEp[0] = 0; fSp[0] = 0; fVal[0] = 0;
  insert(0, 0, 0);
  for (let d = 0; d < MITM_D; d++) {
    let nn = 0;
    const headVal = (d + 1) * POW32[d + 1];
    for (let i = 0; i < fn; i++) {
      const cp = fCp[i], ep = fEp[i], sp = fSp[i], val = fVal[i];
      const base = val - d * POW32[d];
      const cp18 = cp * 18, ep18 = ep * 18, sp18 = sp * 18;
      for (let j = 0; j < MOVES2.length; j++) {
        const m = MOVES2[j];
        const cp2 = cornerMove[cp18 + m], ep2 = edgeMove[ep18 + m], sp2 = slicePermMove[sp18 + m];
        const val2 = headVal + INV_MOVE[m] + 1 + 32 * base;
        if (insert(cp2 * 40320 + ep2, sp2, val2)) {
          if (nn === cap) {
            cap *= 2;
            const g = (a, C) => { const b = new C(cap); b.set(a); return b; };
            nCp = g(nCp, Int32Array); nEp = g(nEp, Int32Array); nSp = g(nSp, Uint8Array); nVal = g(nVal, Float64Array);
          }
          nCp[nn] = cp2; nEp[nn] = ep2; nSp[nn] = sp2; nVal[nn] = val2; nn++;
        }
      }
    }
    const t1 = fCp; fCp = nCp; nCp = t1;
    const t2 = fEp; fEp = nEp; nEp = t2;
    const t3 = fSp; fSp = nSp; nSp = t3;
    const t4 = fVal; fVal = nVal; nVal = t4;
    fn = nn;
    DEBUG('mitm depth', d + 1, 'frontier', fn, 'total', mitmCount);
  }
}
function mitmLookup(cp, ep, sp) {
  const keyCE = cp * 40320 + ep;
  let s = (Math.imul(keyCE, 2654435761) ^ Math.imul(sp + 1, 40503)) & mitmMask;
  for (;;) {
    const k = mitmKeys[s];
    if (k === keyCE && mitmSp[s] === sp) return mitmVals[s];
    if (k === 4294967295) return -1;
    s = (s + 1) & mitmMask;
  }
}
const mitmSeq = new Int8Array(16);
function mitmDecode(packed) {
  let v = packed, n = 0;
  while (v >= 32) { mitmSeq[n++] = (v % 32) - 1; v = Math.floor(v / 32); }
  return n;
}

// ---- lower bounds ----
function dist1Of(twist, flip, slice) {
  let b = twistSlice[twist * 495 + slice];
  const b2 = flipSlice[flip * 495 + slice]; if (b2 > b) b = b2;
  const b3 = flipTwist[(twist << 11) + flip]; if (b3 > b) b = b3;
  return b;
}
function orientLB(twist0, flip0, slice0, cp0, d1min, u10, u20) {
  let b = dist1Of(twist0, flip0, slice0);
  const cd = cornerDistAll[cp0]; if (cd > b) b = cd;
  if (USE_EDGE) { const fe = fE[u10 * 1320 + u20]; if (fe > b) b = fe; }
  if (USE_PDB) {
    if (pdbCS) { const g1 = pdbCS[cp0 * 495 + slice0]; if (g1 > b) b = g1; }
    const g2 = pdbSU1[slice0 * 1320 + u10]; if (g2 > b) b = g2;
    const g3 = pdbSU2[slice0 * 1320 + u20]; if (g3 > b) b = g3;
  }
  let ballBest = 99;
  for (let L = d1min; L <= 16; L++) {
    const v = L + ballC[L][cp0];
    if (v < ballBest) ballBest = v;
    if (USE_EDGE) {
      const ve = L + ballE3[L][u10];
      if (ve < ballBest) ballBest = ve;
      const ve2 = L + ballE3u2[L][u20];
      if (ve2 < ballBest) ballBest = ve2;
      const vf = fE[u10 * 1320 + u20];
      if (vf < ballBest) ballBest = vf;
    }
  }
  if (ballBest > b) b = ballBest;
  return b;
}

// ---- search state ----
const path1 = new Int8Array(24);
const path2 = new Int8Array(48);
let nodeClock = 0, sliceEnd = 0, sliceAbort = false;
let curCube = null, curOrient = null;
let p2sub = 0, p2Abort = false, p2SubcapLimit = P2_SUBCAP;
let statP1 = 0, statP2 = 0, statEndpoints = 0, statAborts = 0, statImprovements = 0, statMitmHits = 0, statMemoHits = 0;
let lastP2Len = 0, lastDepth2 = 0, lastMitmLen = 0;
const p2Idx = [], p2Score = [], p2Cp = [], p2Ep = [], p2Sp = [], p2Move = [];
for (let i = 0; i < 48; i++) { p2Idx.push(new Int32Array(10)); p2Score.push(new Int32Array(10)); p2Cp.push(new Int32Array(10)); p2Ep.push(new Int32Array(10)); p2Sp.push(new Int32Array(10)); p2Move.push(new Int32Array(10)); }

function mergeSeq(moves, n) {
  const out = [];
  for (let i = 0; i < n; i++) {
    const m = moves[i];
    const f = (m / 3) | 0;
    if (out.length && ((out[out.length - 1] / 3) | 0) === f) {
      const combined = (out[out.length - 1] % 3) + 1 + (m % 3) + 1;
      if (combined % 4 === 0) out.pop();
      else out[out.length - 1] = f * 3 + (combined % 4) - 1;
    } else out.push(m);
  }
  return out;
}
const candBuf = new Int8Array(96);
// Records path1[0..L1) + path2[0..depth2) + mitmSeq[0..mitmLen) if it beats the cube's best.
// By construction no junction merges occur, so the recorded length is L1 + depth2 + mitmLen.
function recordCandidate(L1, depth2, mitmLen) {
  let n = 0;
  for (let i = 0; i < L1; i++) candBuf[n++] = path1[i];
  for (let i = 0; i < depth2; i++) candBuf[n++] = path2[i];
  for (let i = 0; i < mitmLen; i++) candBuf[n++] = mitmSeq[i];
  const merged = mergeSeq(candBuf, n);
  lastP2Len = merged.length - L1;
  lastDepth2 = depth2;
  lastMitmLen = mitmLen;
  if (merged.length < curOrient.bestFound) curOrient.bestFound = merged.length;
  if (merged.length < curCube.bestLen) {
    curCube.bestLen = merged.length;
    curCube.best = transformMoves(merged, curOrient);
    statImprovements++;
    curOrient.improves++;
  }
  return merged.length;
}
function transformMoves(moves, orient) {
  let seq = moves;
  if (orient.invFlag) {
    seq = [];
    for (let i = moves.length - 1; i >= 0; i--) seq.push(INV_MOVE[moves[i]]);
  }
  const fb = orient.faceBack;
  return seq.map((m) => fb[(m / 3) | 0] * 3 + (m % 3));
}

// ---- endpoint memo: typed-array open-addressing hash, one per orientation ----
// Key: (corner perm, edge perm, slice perm, last phase-1 face). The last face matters because the
// canonical phase-2 optimum depends on which first moves are allowed.
// Value: provenCap (phase-2 length proven > provenCap), or exact length with the packed sequence,
// or abortedCap (subcap abort at that cap; retry only once the cap drops below it).
function makeMemo() {
  const cap = 1 << 14;
  return {
    cap, mask: cap - 1, count: 0,
    kA: new Uint32Array(cap).fill(4294967295),
    kB: new Uint16Array(cap),
    proven: new Int16Array(cap).fill(-1),
    exact: new Int16Array(cap).fill(-1),
    aborted: new Int16Array(cap).fill(-1),
    pack0: new Float64Array(cap), pack1: new Float64Array(cap), pack2: new Float64Array(cap),
  };
}
function memoGrow(memo) {
  const cap = memo.cap * 2, mask = cap - 1;
  const kA = new Uint32Array(cap).fill(4294967295), kB = new Uint16Array(cap);
  const proven = new Int16Array(cap).fill(-1), exact = new Int16Array(cap).fill(-1), aborted = new Int16Array(cap).fill(-1);
  const pack0 = new Float64Array(cap), pack1 = new Float64Array(cap), pack2 = new Float64Array(cap);
  for (let i = 0; i < memo.cap; i++) {
    const keyCE = memo.kA[i];
    if (keyCE === 4294967295) continue;
    const kb = memo.kB[i];
    let s = (Math.imul(keyCE, 2654435761) ^ Math.imul(kb + 1, 40503)) & mask;
    while (kA[s] !== 4294967295) s = (s + 1) & mask;
    kA[s] = keyCE; kB[s] = kb;
    proven[s] = memo.proven[i]; exact[s] = memo.exact[i]; aborted[s] = memo.aborted[i];
    pack0[s] = memo.pack0[i]; pack1[s] = memo.pack1[i]; pack2[s] = memo.pack2[i];
  }
  memo.cap = cap; memo.mask = mask;
  memo.kA = kA; memo.kB = kB; memo.proven = proven; memo.exact = exact; memo.aborted = aborted;
  memo.pack0 = pack0; memo.pack1 = pack1; memo.pack2 = pack2;
}
// Returns the slot for (keyCE, kb), inserting an empty entry when insert is true; -1 when absent.
function memoSlot(memo, keyCE, kb, insert) {
  let s = (Math.imul(keyCE, 2654435761) ^ Math.imul(kb + 1, 40503)) & memo.mask;
  for (;;) {
    const k = memo.kA[s];
    if (k === keyCE && memo.kB[s] === kb) return s;
    if (k === 4294967295) {
      if (!insert) return -1;
      memo.kA[s] = keyCE; memo.kB[s] = kb; memo.count++;
      if (memo.count * 10 > memo.cap * 7) {
        memoGrow(memo);
        return memoSlot(memo, keyCE, kb, false);
      }
      return s;
    }
    s = (s + 1) & memo.mask;
  }
}
function packSeqToMemo(memo, slot, depth2, mitmLen) {
  let p0 = 0, p1 = 0, p2 = 0, n = 0;
  for (let i = 0; i < depth2; i++, n++) {
    const dgt = path2[i] + 1;
    if (n < 10) p0 += dgt * POW32[n]; else if (n < 20) p1 += dgt * POW32[n - 10]; else p2 += dgt * POW32[n - 20];
  }
  for (let i = 0; i < mitmLen; i++, n++) {
    const dgt = mitmSeq[i] + 1;
    if (n < 10) p0 += dgt * POW32[n]; else if (n < 20) p1 += dgt * POW32[n - 10]; else p2 += dgt * POW32[n - 20];
  }
  memo.pack0[slot] = p0; memo.pack1[slot] = p1; memo.pack2[slot] = p2;
}
function unpackMemoSeq(memo, slot, len) {
  let p0 = memo.pack0[slot], p1 = memo.pack1[slot], p2 = memo.pack2[slot];
  for (let i = 0; i < len; i++) {
    if (i < 10) { path2[i] = (p0 % 32) - 1; p0 = Math.floor(p0 / 32); }
    else if (i < 20) { path2[i] = (p1 % 32) - 1; p1 = Math.floor(p1 / 32); }
    else { path2[i] = (p2 % 32) - 1; p2 = Math.floor(p2 / 32); }
  }
}

// ---- phase 2: IDA* proving the exact optimum per endpoint ----
// DFS with limit lambda on the phase-2 length; children ordered by lower bound; MITM exact finish
// accepted only when its first face differs from the path's last face (merge-free junction), so the
// first lambda that finds a solution is the exact optimum.
function phase2DFS(depth, cp, ep, sp, last, lambda, L1) {
  nodeClock++;
  statP2++;
  if (nodeClock >= sliceEnd) { sliceAbort = true; return false; }
  if (++p2sub > p2SubcapLimit) { p2Abort = true; return false; }
  const lb = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  if (depth + lb > lambda) return false;
  if (lb === 0) { recordCandidate(L1, depth, 0); return true; }
  const packed = mitmLookup(cp, ep, sp);
  if (packed >= 0) {
    const ml = mitmDecode(packed);
    if (depth + ml > lambda) return false;
    if (ml === 0 || ((mitmSeq[0] / 3) | 0) !== last) {
      statMitmHits++;
      recordCandidate(L1, depth, ml);
      return true;
    }
    // First MITM move would merge with the path tail: expand canonical children instead;
    // the optimum is still found (and proven) through them.
  }
  const next = NEXT2[last];
  const n = next.length;
  const idx = p2Idx[depth], score = p2Score[depth], cC = p2Cp[depth], cE = p2Ep[depth], cS = p2Sp[depth], cM = p2Move[depth];
  for (let k = 0; k < n; k++) {
    const m = next[k];
    cM[k] = m;
    cC[k] = cornerMove[cp * 18 + m];
    cE[k] = edgeMove[ep * 18 + m];
    cS[k] = slicePermMove[sp * 18 + m];
    score[k] = Math.max(cornerSlice[cC[k] * 24 + cS[k]], edgeSlice[cE[k] * 24 + cS[k]]);
    idx[k] = k;
  }
  for (let i = 1; i < n; i++) {
    const v = idx[i], sv = score[v];
    let j = i - 1;
    while (j >= 0 && score[idx[j]] > sv) { idx[j + 1] = idx[j]; j--; }
    idx[j + 1] = v;
  }
  for (let ii = 0; ii < n; ii++) {
    const k = idx[ii];
    if (depth + 1 + score[k] > lambda) continue;
    path2[depth] = cM[k];
    if (phase2DFS(depth + 1, cC[k], cE[k], cS[k], (cM[k] / 3) | 0, lambda, L1)) return true;
    if (sliceAbort || p2Abort) return false;
  }
  return false;
}
// Solves one endpoint exactly up to cap = bestLen - L1 - 1. Returns 1 = exact optimum found and
// recorded, 0 = proven no improvement at this cap, -1 = slice abort, -2 = subcap abort.
// Memo proven bounds let a later visit resume IDA* above the last completed lambda.
function solvePhase2(cp, ep, sp, last, L1, memo, slot, lb2) {
  const cap = curCube.bestLen - L1 - 1;
  p2sub = 0;
  p2Abort = false;
  let lambda = Math.max(lb2, memo.proven[slot] + 1);
  for (; lambda <= cap; lambda++) {
    const found = phase2DFS(0, cp, ep, sp, last, lambda, L1);
    if (sliceAbort) { memo.proven[slot] = lambda - 1; return -1; }
    if (p2Abort) { memo.proven[slot] = lambda - 1; memo.aborted[slot] = cap; return -2; }
    if (found) {
      memo.exact[slot] = lastP2Len;
      packSeqToMemo(memo, slot, lastDepth2, lastMitmLen);
      memo.aborted[slot] = -1;
      return 1;
    }
    memo.proven[slot] = lambda;
  }
  return 0;
}

// ---- endpoint processing ----
function pushRetry(orient, cp, ep, sp, last, L1, abortedCap) {
  const keyCE = cp * 40320 + ep;
  const kb = sp * 7 + last;
  const key = keyCE * 168 + kb;
  if (orient.retryKeys.has(key)) return;
  orient.retryKeys.add(key);
  const path = [];
  for (let i = 0; i < L1; i++) path.push(path1[i]);
  orient.retry.push({ cp, ep, sp, last, L1, abortedCap, path, key });
}
// Returns 0 = resolved, 1 = unresolved (subcap abort; level not clean), 2 = slice abort.
function processEndpoint(lv, d) {
  const orient = curOrient;
  if (d > 0 && IN2[lv.fMove[d - 1]]) return 0;
  const L1 = d;
  const cap = curCube.bestLen - L1 - 1;
  if (cap < 0) return 0;
  const cp = lv.fCp[d], epc = lv.fEpc[d], spc = lv.fSpc[d];
  const last = d === 0 ? 6 : (lv.fMove[d - 1] / 3) | 0;
  if (!orient.memo) orient.memo = makeMemo();
  const memo = orient.memo;
  const slot = memoSlot(memo, cp * 40320 + epc, spc * 7 + last, true);
  if (memo.exact[slot] >= 0) {
    const e = memo.exact[slot];
    if (L1 + e < curCube.bestLen) {
      for (let i = 0; i < L1; i++) path1[i] = lv.fMove[i];
      unpackMemoSeq(memo, slot, e);
      recordCandidate(L1, e, 0);
      statMemoHits++;
    }
    return 0;
  }
  const lb2 = Math.max(cornerSlice[cp * 24 + spc], edgeSlice[epc * 24 + spc]);
  if (lb2 > cap) { if (cap > memo.proven[slot]) memo.proven[slot] = cap; return 0; }
  if (memo.proven[slot] >= cap) { statMemoHits++; return 0; }
  if (memo.aborted[slot] >= 0 && cap >= memo.aborted[slot]) {
    for (let i = 0; i < L1; i++) path1[i] = lv.fMove[i];
    pushRetry(orient, cp, epc, spc, last, L1, memo.aborted[slot]);
    return 1;
  }
  for (let i = 0; i < L1; i++) path1[i] = lv.fMove[i];
  statEndpoints++;
  orient.endpoints++;
  lv.endpoints++;
  if (L1 + lb2 < orient.promise) orient.promise = L1 + lb2;
  const r = solvePhase2(cp, epc, spc, last, L1, memo, slot, lb2);
  if (r === -1) return 2;
  if (r === -2) {
    statAborts++;
    pushRetry(orient, cp, epc, spc, last, L1, cap);
    return 1;
  }
  return 0;
}
function processRetries(orient) {
  if (!orient.retry.length) return;
  const kept = [];
  for (const entry of orient.retry) {
    if (sliceAbort) { kept.push(entry); continue; }
    const cap = curCube.bestLen - entry.L1 - 1;
    const memo = orient.memo;
    const slot = memoSlot(memo, entry.cp * 40320 + entry.ep, entry.sp * 7 + entry.last, false);
    let drop = false;
    if (cap < 0) drop = true;
    else if (slot >= 0 && memo.exact[slot] >= 0) {
      const e = memo.exact[slot];
      if (entry.L1 + e < curCube.bestLen) {
        for (let i = 0; i < entry.L1; i++) path1[i] = entry.path[i];
        unpackMemoSeq(memo, slot, e);
        recordCandidate(entry.L1, e, 0);
      }
      drop = true;
    } else if (slot >= 0 && memo.proven[slot] >= cap) drop = true;
    else if (cap < entry.abortedCap) {
      for (let i = 0; i < entry.L1; i++) path1[i] = entry.path[i];
      const lb2 = Math.max(cornerSlice[entry.cp * 24 + entry.sp], edgeSlice[entry.ep * 24 + entry.sp]);
      statEndpoints++;
      orient.endpoints++;
      const r = solvePhase2(entry.cp, entry.ep, entry.sp, entry.last, entry.L1, memo, slot, lb2);
      if (r === -1) { /* slice abort: keep entry */ }
      else if (r === -2) { entry.abortedCap = cap; statAborts++; }
      else drop = true;
    }
    if (drop) orient.retryKeys.delete(entry.key);
    else kept.push(entry);
  }
  orient.retry = kept;
}

// ---- phase-1 level search: resumable iterative DFS per exact phase-1 length ----
// Levels run in ascending L1 order and each level is finished before the next starts, so every
// endpoint at shallow lengths (where the phase-2 cap is largest) is tried early. Children carry
// only twist/flip/slice/corner coordinates; the edge array is copied once per descent. Every
// prune is taken against the cube's current best length, which only drops, so a finished level
// stays a valid proof.
function makeLevel(L1, orient) {
  const lv = {
    L1, sp: 1, done: false, clean: true, nodes: 0, endpoints: 0,
    fTwist: new Int32Array(24), fFlip: new Int32Array(24), fSlice: new Int32Array(24), fCp: new Int32Array(24),
    fLast: new Int32Array(24), fIdx: new Int32Array(24), fN: new Int32Array(24), fMove: new Int32Array(24),
    fEpc: new Int32Array(24), fSpc: new Int32Array(24), fU1: new Int32Array(24), fU2: new Int32Array(24),
    epSt: new Int32Array(24 * 12),
    cTwist: new Int32Array(24 * 18), cFlip: new Int32Array(24 * 18), cSlice: new Int32Array(24 * 18), cCp: new Int32Array(24 * 18),
    cMove: new Int32Array(24 * 18), cKey: new Int32Array(24 * 18), cOrd: new Int32Array(24 * 18),
    cEpc: new Int32Array(24 * 18), cSpc: new Int32Array(24 * 18), cU1: new Int32Array(24 * 18), cU2: new Int32Array(24 * 18),
  };
  for (let i = 0; i < 12; i++) lv.epSt[i] = orient.ep0[i];
  lv.fTwist[0] = orient.twist0; lv.fFlip[0] = orient.flip0; lv.fSlice[0] = orient.slice0; lv.fCp[0] = orient.cp0;
  lv.fU1[0] = orient.u10; lv.fU2[0] = orient.u20;
  lv.fLast[0] = 6; lv.fIdx[0] = -1;
  return lv;
}
const sortCounts = new Int32Array(512);
const epScratch = new Int32Array(12);
// ORDER_MODE: 0 fixed, 1 dist1, 2 estimate (lvlBound), 3 dist1 then estimate.
const ORDER_MODE = process.env.RUBIK_ORDER === 'fixed' ? 0 : process.env.RUBIK_ORDER === 'mix' ? 3 : process.env.RUBIK_ORDER === 'est2' ? 4 : process.env.RUBIK_ORDER === 'dist1' ? 1 : 2;
function runLevel(lv) {
  const L1 = lv.L1;
  while (lv.sp > 0) {
    const d = lv.sp - 1;
    if (lv.fIdx[d] === -1) {
      if (nodeClock >= sliceEnd) { sliceAbort = true; return; }
      nodeClock++;
      statP1++;
      lv.nodes++;
      const rem = L1 - d;
      if (rem === 0) {
        const r = processEndpoint(lv, d);
        if (r === 2) return;
        if (r === 1) lv.clean = false;
        lv.sp--;
        continue;
      }
      const cp = lv.fCp[d];
      const bestLen = curCube.bestLen;
      const twist = lv.fTwist[d], flip = lv.fFlip[d], slice = lv.fSlice[d];
      if (!FT_CHILD && flipTwist[(twist << 11) + flip] > rem) { lv.sp--; continue; }
      let nodeLb = lvlBound[rem][cp];
      if (USE_EDGE) {
        const eb = ballE3[rem][lv.fU1[d]]; if (eb > nodeLb) nodeLb = eb;
        const eb2 = ballE3u2[rem][lv.fU2[d]]; if (eb2 > nodeLb) nodeLb = eb2;
        const fe = fE[lv.fU1[d] * 1320 + lv.fU2[d]] - rem; if (fe > nodeLb) nodeLb = fe;
      }
      if (USE_PDB) {
        if (pdbCS) { const g1 = pdbCS[cp * 495 + slice] - rem; if (g1 > nodeLb) nodeLb = g1; }
        const g2 = pdbSU1[slice * 1320 + lv.fU1[d]] - rem; if (g2 > nodeLb) nodeLb = g2;
        const g3 = pdbSU2[slice * 1320 + lv.fU2[d]] - rem; if (g3 > nodeLb) nodeLb = g3;
      }
      if (L1 + nodeLb >= bestLen) { lv.sp--; continue; }
      const t18 = twist * 18, f18 = flip * 18, s18 = slice * 18, cp18 = cp * 18;
      const rem1 = rem - 1;
      const b = d * 18;
      const tsBase = (twist * 495 + slice) * 18, fsBase = (flip * 495 + slice) * 18;
      const cbBase = (rem1 * 40320 + cp) * 18;
      const capL1 = bestLen - L1 - 1;
      const next = NEXT1[lv.fLast[d]];
      let cnt = 0;
      for (let k = 0; k < next.length; k++) {
        const m = next[k];
        let d1c, ct, cf;
        if (USE_COMBINED) {
          d1c = tsMovePrun[tsBase + m];
          if (d1c > rem1) continue;
          const v2 = fsMovePrun[fsBase + m]; if (v2 > d1c) d1c = v2;
          if (d1c > rem1) continue;
          ct = twistMove[t18 + m]; cf = flipMove[f18 + m];
        } else {
          ct = twistMove[t18 + m];
          const cs = sliceMove[s18 + m];
          d1c = twistSlice[ct * 495 + cs];
          if (d1c > rem1) continue;
          cf = flipMove[f18 + m];
          const v2 = flipSlice[cf * 495 + cs]; if (v2 > d1c) d1c = v2;
          if (d1c > rem1) continue;
        }
        if (FT_CHILD) {
          const v3 = flipTwist[(ct << 11) + cf]; if (v3 > d1c) d1c = v3;
          if (d1c > rem1) continue;
        }
        const j = b + cnt;
        if (rem1 === 0) {
          const cc = cornerMove[cp18 + m];
          const q = moveEp[m];
          const eb = d * 12;
          // Slice-perm rank first (4 edge lookups): cornerSlice alone rejects most endpoints.
          epScratch[8] = lv.epSt[eb + q[8]]; epScratch[9] = lv.epSt[eb + q[9]];
          epScratch[10] = lv.epSt[eb + q[10]]; epScratch[11] = lv.epSt[eb + q[11]];
          const spc = rankLehmer(epScratch, 4, 8);
          const csLb = cornerSlice[cc * 24 + spc];
          if (csLb > capL1) continue;
          for (let i = 0; i < 8; i++) epScratch[i] = lv.epSt[eb + q[i]];
          const epc = rankPerm(epScratch, 8);
          const esLb = edgeSlice[epc * 24 + spc];
          const lb2 = csLb > esLb ? csLb : esLb;
          if (lb2 > capL1) continue;
          lv.cEpc[j] = epc; lv.cSpc[j] = spc; lv.cKey[j] = lb2;
        } else if (ORDER_MODE === 2 || ORDER_MODE === 3 || ORDER_MODE === 4) {
          let lb = cornerBoundMove[cbBase + m];
          if (USE_EDGE) {
            const eb = edgeBoundMove[(rem1 * 1320 + lv.fU1[d]) * 18 + m]; if (eb > lb) lb = eb;
            const eb2 = edgeBoundMove2[(rem1 * 1320 + lv.fU2[d]) * 18 + m]; if (eb2 > lb) lb = eb2;
          }
          if (ORDER_MODE === 4) {
            const cs = sliceMove[s18 + m];
            const cu1 = urtoulMove[lv.fU1[d] * 18 + m], cu2 = ubtodfMove[lv.fU2[d] * 18 + m];
            if (USE_EDGE) { const fe = fE[cu1 * 1320 + cu2] - rem1; if (fe > lb) lb = fe; }
            if (USE_PDB) {
              const g2 = pdbSU1[cs * 1320 + cu1] - rem1; if (g2 > lb) lb = g2;
              const g3 = pdbSU2[cs * 1320 + cu2] - rem1; if (g3 > lb) lb = g3;
            }
            if (L1 + lb >= bestLen) continue;
          }
          lv.cKey[j] = ORDER_MODE === 3 ? d1c * 32 + lb : lb;
        } else {
          lv.cKey[j] = d1c;
        }
        lv.cTwist[j] = ct; lv.cFlip[j] = cf; lv.cSlice[j] = sliceMove[s18 + m]; lv.cMove[j] = m;
        cnt++;
      }
      if (ORDER_MODE !== 0 || rem1 === 0) {
        let maxKey = 0;
        for (let k = 0; k < cnt; k++) { const key = lv.cKey[b + k]; if (key > maxKey) maxKey = key; }
        for (let v = 0; v <= maxKey; v++) sortCounts[v] = 0;
        for (let k = 0; k < cnt; k++) sortCounts[lv.cKey[b + k]]++;
        let off = 0;
        for (let v = 0; v <= maxKey; v++) { const c = sortCounts[v]; sortCounts[v] = off; off += c; }
        for (let k = 0; k < cnt; k++) lv.cOrd[b + sortCounts[lv.cKey[b + k]]++] = k;
      } else {
        for (let k = 0; k < cnt; k++) lv.cOrd[b + k] = k;
      }
      lv.fN[d] = cnt;
      lv.fIdx[d] = 0;
      if (cnt === 0) lv.sp--;
      continue;
    }
    if (lv.fIdx[d] < lv.fN[d]) {
      const b = d * 18;
      const k = lv.cOrd[b + lv.fIdx[d]++];
      const m = lv.cMove[b + k];
      lv.fMove[d] = m;
      const nd = d + 1;
      lv.fTwist[nd] = lv.cTwist[b + k]; lv.fFlip[nd] = lv.cFlip[b + k]; lv.fSlice[nd] = lv.cSlice[b + k];
      lv.fCp[nd] = cornerMove[lv.fCp[d] * 18 + m];
      lv.fU1[nd] = urtoulMove[lv.fU1[d] * 18 + m];
      lv.fU2[nd] = ubtodfMove[lv.fU2[d] * 18 + m];
      lv.fLast[nd] = (m / 3) | 0; lv.fIdx[nd] = -1;
      if (nd < L1) {
        const q = moveEp[m];
        const eb = d * 12, nb = nd * 12;
        for (let i = 0; i < 12; i++) lv.epSt[nb + i] = lv.epSt[eb + q[i]];
      } else {
        lv.fEpc[nd] = lv.cEpc[b + k]; lv.fSpc[nd] = lv.cSpc[b + k];
      }
      lv.sp++;
      continue;
    }
    lv.sp--;
  }
  lv.done = true;
}

function makeOrient(cube, st, invFlag, faceBack) {
  const twist0 = twistGet(st.co), flip0 = flipGet(st.eo), slice0 = sliceGet(st.ep);
  const cp0 = rankPerm(st.cp, 8);
  const d1min = dist1Of(twist0, flip0, slice0);
  const u10 = edge3Get(st.ep, 0);
  const u20 = edge3Get(st.ep, 3);
  return {
    cube, st, invFlag, faceBack, twist0, flip0, slice0, cp0, u10, u20,
    ep0: Int32Array.from(st.ep),
    d1min, lbRoot: orientLB(twist0, flip0, slice0, cp0, d1min, u10, u20),
    levels: new Map(), memo: null, retry: [], retryKeys: new Set(),
    nodes: 0, endpoints: 0, improves: 0, bestFound: 99, proven: false, stalledBest: -1, promise: 99, curLevel: 99,
  };
}
function levelNeeded(orient, L1) {
  if (L1 > 16 || L1 >= curCube.bestLen) return false;
  let lb = lvlBound[L1][orient.cp0];
  if (USE_EDGE) {
    const eb = ballE3[L1][orient.u10]; if (eb > lb) lb = eb;
    const eb2 = ballE3u2[L1][orient.u20]; if (eb2 > lb) lb = eb2;
    const fe = fE[orient.u10 * 1320 + orient.u20] - L1; if (fe > lb) lb = fe;
  }
  if (USE_PDB) {
    if (pdbCS) { const g1 = pdbCS[orient.cp0 * 495 + orient.slice0] - L1; if (g1 > lb) lb = g1; }
    const g2 = pdbSU1[orient.slice0 * 1320 + orient.u10] - L1; if (g2 > lb) lb = g2;
    const g3 = pdbSU2[orient.slice0 * 1320 + orient.u20] - L1; if (g3 > lb) lb = g3;
  }
  if (L1 + lb >= curCube.bestLen) return false;
  return true;
}
const LEVEL_RR = process.env.RUBIK_LEVELS === 'rr';
function runOrient(orient, slice) {
  curCube = orient.cube;
  curOrient = orient;
  sliceEnd = nodeClock + slice;
  sliceAbort = false;
  const startClock = nodeClock;
  if (orient.lbRoot >= curCube.bestLen) { orient.proven = true; return 0; }
  processRetries(orient);
  if (LEVEL_RR) {
    let anyUnfinished = true;
    while (anyUnfinished && nodeClock < sliceEnd) {
      anyUnfinished = false;
      const L1max = Math.min(16, curCube.bestLen - 1);
      for (let L1 = orient.d1min; L1 <= L1max; L1++) {
        if (nodeClock >= sliceEnd) break;
        if (!levelNeeded(orient, L1)) continue;
        let lv = orient.levels.get(L1);
        if (lv && lv.done) continue;
        anyUnfinished = true;
        if (!lv) { lv = makeLevel(L1, orient); orient.levels.set(L1, lv); }
        const savedEnd = sliceEnd;
        sliceEnd = Math.min(savedEnd, nodeClock + 100000);
        runLevel(lv);
        sliceEnd = savedEnd;
        if (nodeClock < sliceEnd) sliceAbort = false;
      }
    }
  } else {
    while (nodeClock < sliceEnd) {
      const L1max = Math.min(16, curCube.bestLen - 1);
      let lv = null;
      for (let L1 = orient.d1min; L1 <= L1max; L1++) {
        if (!levelNeeded(orient, L1)) continue;
        const cand = orient.levels.get(L1);
        if (!cand || !cand.done) { lv = cand || makeLevel(L1, orient); orient.levels.set(L1, lv); break; }
      }
      if (!lv) break;
      orient.curLevel = lv.L1;
      runLevel(lv);
      if (sliceAbort) break;
    }
  }
  orient.nodes += nodeClock - startClock;
  let proven = curCube.bestLen <= orient.lbRoot;
  if (!proven && orient.retry.length === 0) {
    proven = true;
    const L1max = Math.min(16, curCube.bestLen - 1);
    for (let L1 = orient.d1min; L1 <= L1max; L1++) {
      if (!levelNeeded(orient, L1)) continue;
      const lv = orient.levels.get(L1);
      if (!lv || !lv.done) { proven = false; break; }
    }
  }
  if (proven) orient.proven = true;
  return nodeClock - startClock;
}

// Classic Kociemba fallback: guarantees an incumbent for any cube, using the same exact phase 2.
function fallbackSolve(cube) {
  const orient = cube.orients[0];
  curCube = cube;
  curOrient = orient;
  sliceEnd = Infinity;
  sliceAbort = false;
  p2SubcapLimit = 5000000;
  if (!orient.memo) orient.memo = makeMemo();
  for (let L1 = orient.d1min; L1 <= 16 && cube.best === null; L1++) {
    const dfs = (d, twist, flip, slice, cp, last, epA) => {
      nodeClock++;
      statP1++;
      if (cube.best !== null) return true;
      if (dist1Of(twist, flip, slice) > L1 - d) return false;
      if (d === L1) {
        if (d > 0 && IN2[path1[d - 1]]) return false;
        const epc = rankLehmer(epA, 8, 0), spc = rankLehmer(epA, 4, 8);
        const slot = memoSlot(orient.memo, cp * 40320 + epc, spc * 7 + last, true);
        const lb2 = Math.max(cornerSlice[cp * 24 + spc], edgeSlice[epc * 24 + spc]);
        solvePhase2(cp, epc, spc, last, L1, orient.memo, slot, lb2);
        return cube.best !== null;
      }
      for (const m of NEXT1[last]) {
        path1[d] = m;
        const q = moveEp[m];
        const epB = new Array(12);
        for (let i = 0; i < 12; i++) epB[i] = epA[q[i]];
        if (dfs(d + 1, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cornerMove[cp * 18 + m], (m / 3) | 0, epB)) return true;
      }
      return false;
    };
    dfs(0, orient.twist0, orient.flip0, orient.slice0, orient.cp0, 6, Array.from(orient.ep0));
  }
  p2SubcapLimit = P2_SUBCAP;
}

// ---- main ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

buildMoveTables();
lap('move tables');
buildPruning();
lap('pruning');
buildMitm();
lap('mitm');

const cubes = [];
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').replace(/[^URFDLB]/g, '').slice(0, 54);
  const st = parseCube(text);
  const cube = { id, bestLen: 99, best: null, orients: [], globalLB: 0 };
  for (let axis = 0; axis < 3; axis++) {
    const stRot = axis === 0 ? st : parseCube(rotateFacelets(text, axis));
    cube.orients.push(makeOrient(cube, stRot, false, ROT[axis].faceBack));
    cube.orients.push(makeOrient(cube, invertState(stRot), true, ROT[axis].faceBack));
  }
  cube.globalLB = Math.max(...cube.orients.map((o) => o.lbRoot));
  cubes.push(cube);
}
lap('parsed');

// Phase A: small round-robin slices until every cube has an incumbent and every orientation seeded.
{
  const A_SLICE = 100000;
  const aBudget = Math.floor(GLOBAL_BUDGET * A_FRAC);
  for (const cube of cubes) for (const orient of cube.orients) if (!orient.proven) runOrient(orient, 30000);
  for (let round = 0; round < 24 && nodeClock < aBudget; round++) {
    let pending = false;
    for (let oi = 0; oi < 6; oi++) {
      for (const cube of cubes) {
        const orient = cube.orients[oi];
        if (orient.proven) continue;
        if (cube.best !== null && orient.nodes > 0) continue;
        if (cube.bestLen <= cube.globalLB) continue;
        pending = true;
        if (nodeClock >= aBudget) break;
        runOrient(orient, A_SLICE);
      }
      if (nodeClock >= aBudget) break;
    }
    if (!pending) break;
  }
  for (const cube of cubes) if (cube.best === null) fallbackSolve(cube);
}
lap('phase A');

// Phase B: concentrate 500k-node slices on the (cube, orientation) with the largest gap to its
// lower bound, weighted by the marginal score value of one move at the cube's current length.
{
  const B_SLICE = process.env.RUBIK_FOCUS === '1' ? 2000000 : 500000;
  while (nodeClock < GLOBAL_BUDGET) {
    let pickOrient = null, pickScore = 0;
    for (const cube of cubes) {
      if (cube.bestLen <= cube.globalLB) continue;
      const w = 1 / (cube.bestLen * cube.bestLen * cube.bestLen);
      for (const orient of cube.orients) {
        if (orient.proven) continue;
        if (orient.stalledBest === cube.bestLen) continue;
        const gap = cube.bestLen - orient.lbRoot;
        if (gap <= 0) continue;
        let score = gap * gap * w;
        if (process.env.RUBIK_FOCUS !== '1') score /= (1 + orient.nodes / 3000000);
        if (orient.bestFound === cube.bestLen) score *= process.env.RUBIK_FOCUS === '1' ? 2 : 1.5;
        if (USE_YIELD) score *= orient.nodes === 0 ? 1 : Math.min(4, 0.25 + orient.endpoints / Math.max(1, orient.nodes / 2000));
        if (process.env.RUBIK_ALLOC !== 'old') {
          if (process.env.RUBIK_FOCUS !== '1' && orient.curLevel < 13) score *= 1 + (13 - orient.curLevel) * 0.7;
          if (orient.promise <= cube.bestLen - 1) score *= 1 + (cube.bestLen - orient.promise) * 0.4;
        }
        if (score > pickScore) { pickScore = score; pickOrient = orient; }
      }
    }
    if (!pickOrient) break;
    const n = runOrient(pickOrient, Math.min(B_SLICE, GLOBAL_BUDGET - nodeClock));
    if (n === 0) pickOrient.stalledBest = pickOrient.cube.bestLen;
  }
}
for (const cube of cubes) {
  DEBUG(cube.id, 'best', cube.bestLen, 'lb', cube.globalLB,
    'orientNodes', cube.orients.map((o) => o.nodes).join(','),
    'endpoints', cube.orients.map((o) => o.endpoints).join(','),
    'improves', cube.orients.map((o) => o.improves).join(','),
    'proven', cube.orients.map((o) => (o.proven ? 1 : 0)).join(''));
  cube.orients.forEach((o, oi) => {
    const parts = [...o.levels.entries()].sort((a, b) => a[0] - b[0]).map(([L1, lv]) => `${L1}${lv.done ? '*' : ''}:${lv.nodes}/${lv.endpoints}`);
    DEBUG(cube.id, 'orient', oi, 'd1min', o.d1min, 'lb', o.lbRoot, 'levels', parts.join(' '), 'retry', o.retry.length);
  });
}
DEBUG('nodeClock', nodeClock, 'p1', statP1, 'p2', statP2, 'endpoints', statEndpoints, 'aborts', statAborts, 'mitmHits', statMitmHits, 'memoHits', statMemoHits, 'improvements', statImprovements, 'mitmCount', mitmCount);
lap('search done');

for (const cube of cubes) {
  mkdirSync(join(O, cube.id), { recursive: true });
  writeFileSync(join(O, cube.id, 'solution.txt'), (cube.best ?? []).map(moveName).join(' ') + '\n');
}
