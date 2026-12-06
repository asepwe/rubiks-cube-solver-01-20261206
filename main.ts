// Two-phase Rubik's Cube solver (Kociemba): phase 1 to the subgroup <U,D,R2,F2,L2,B2>, phase 2 inside it.
// Deterministic: search budgets count nodes, never the clock. All tables are generated at runtime.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG = process.env.RUBIK_DEBUG ? (...a) => console.error(...a) : () => {};
const T0 = Date.now();
const lap = (label) => { if (process.env.RUBIK_DEBUG) console.error(label, ((Date.now() - T0) / 1000).toFixed(2) + 's'); };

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
function urfGet(cp) {
  let sr = 0, k = 0;
  const seq = [0, 0, 0, 0, 0, 0];
  for (let i = 0; i < 8; i++) if (cp[i] <= 5) { sr += CNK[i][k + 1]; seq[k] = cp[i]; k++; }
  return sr * 720 + rankPerm(seq, 6);
}
function urfSet(cp, v) {
  let sr = (v / 720) | 0;
  const pos = [0, 0, 0, 0, 0, 0];
  for (let k = 6; k >= 1; k--) { let x = k - 1; while (CNK[x + 1][k] <= sr) x++; pos[k - 1] = x; sr -= CNK[x][k]; }
  const seq = [0, 0, 0, 0, 0, 0];
  unrankPerm(v % 720, 6, seq, 0);
  let used = 0;
  for (let k = 0; k < 6; k++) { cp[pos[k]] = seq[k]; used |= 1 << pos[k]; }
  let c = 6;
  for (let i = 0; i < 8; i++) if (!(used & (1 << i))) cp[i] = c++;
}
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
function csGet(cp) {
  let sr = 0, k = 0;
  for (let i = 0; i < 8; i++) if (cp[i] <= 5) { sr += CNK[i][k + 1]; k++; }
  return sr;
}
function csSet(cp, v) {
  const pos = [0, 0, 0, 0, 0, 0];
  for (let k = 6; k >= 1; k--) { let x = k - 1; while (CNK[x + 1][k] <= v) x++; pos[k - 1] = x; v -= CNK[x][k]; }
  let used = 0;
  for (let k = 0; k < 6; k++) { cp[pos[k]] = k; used |= 1 << pos[k]; }
  let c = 6;
  for (let i = 0; i < 8; i++) if (!(used & (1 << i))) cp[i] = c++;
}
const slicePermGet = (ep) => rankLehmer(ep, 4, 8);

// ---- move tables ----
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [];
  for (let f = 0; f < 6; f++) {
    if (f === last || f === last - 3) continue;
    for (let p = 0; p < 3; p++) a.push(f * 3 + p);
  }
  NEXT1.push(a);
  NEXT2.push(MOVES2.filter((m) => { const f = (m / 3) | 0; return f !== last && f !== last - 3; }));
}
const moveEp = [];
let twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove, urfMove, urtoulMove, ubtodfMove, csMove;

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
  twistMove = new Int32Array(2187 * 18);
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
  flipMove = new Int32Array(2048 * 18);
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
  sliceMove = new Int32Array(495 * 18);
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
  cornerMove = new Int32Array(40320 * 18);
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
  edgeMove = new Int32Array(40320 * 18);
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
  urfMove = new Int32Array(20160 * 18);
  for (let v = 0; v < 20160; v++) {
    urfSet(cp, v);
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][0];
      w1c.set(cp);
      let cur = w1c, nxt = w2c;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 8; i++) nxt[i] = cur[P[i]];
        urfMove[v * 18 + f * 3 + p] = urfGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  csMove = new Int32Array(28 * 18);
  for (let v = 0; v < 28; v++) {
    csSet(cp, v);
    for (let f = 0; f < 6; f++) {
      const P = BASIC[f][0];
      w1c.set(cp);
      let cur = w1c, nxt = w2c;
      for (let p = 0; p < 3; p++) {
        for (let i = 0; i < 8; i++) nxt[i] = cur[P[i]];
        csMove[v * 18 + f * 3 + p] = csGet(nxt);
        const t = cur; cur = nxt; nxt = t;
      }
    }
  }
  urtoulMove = new Int32Array(1320 * 18);
  ubtodfMove = new Int32Array(1320 * 18);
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

// ---- pruning tables (BFS) ----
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
// Relax a phase-2-metric distance over all 18 moves into a 1-Lipschitz total lower bound:
// any G1 endpoint rem moves away has phase-2 length >= f(state) - rem, so total >= f(state).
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
function relaxSingle(f, T, size) {
  const buckets = [];
  for (let s = 0; s < size; s++) { const d = f[s]; if (d !== 255) (buckets[d] ??= []).push(s); }
  for (let d = 0; d < buckets.length; d++) {
    const bucket = buckets[d];
    if (!bucket) continue;
    for (let bi = 0; bi < bucket.length; bi++) {
      const s = bucket[bi];
      if (f[s] !== d) continue;
      const bs = s * 18;
      for (let m = 0; m < 18; m++) {
        const t = T[bs + m];
        if (f[t] > d + 1) { f[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
      }
    }
  }
  return f;
}

let twistSlice, flipSlice, flipTwist, sliceURtoUL, sliceUBtoDF, cornerDistAll, subsetTwist, subsetFlip;
let cornerSlice, edgeSlice, cornerSliceMin, cornerSliceK = 3, edge6Phase2, urfPhase2;
let ballC, ballU, ballE, dist2e6, dist2urf;

// Ball-min bounds: ballX[r][s] = minimum phase-2-metric distance over all coordinates within
// r arbitrary moves of s. An endpoint rem moves away has phase-2 length >= ballX[rem][s],
// so a level-L1 node satisfies total >= L1 + ballX[rem][s].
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
function ballMinPair(TA, A, TB, B, base, R) {
  const TAB = new Int32Array(A * 18);
  for (let i = 0; i < A * 18; i++) TAB[i] = TA[i] * B;
  const out = [base];
  let g = base;
  for (let r = 1; r <= R; r++) {
    const gn = new Uint8Array(A * B);
    let mx = 0;
    for (let a = 0; a < A; a++) {
      const ba = a * 18;
      for (let b = 0; b < B; b++) {
        const s = a * B + b;
        let mn = g[s];
        const bb = b * 18;
        for (let m = 0; m < 18; m++) { const v = g[TAB[ba + m] + TB[bb + m]]; if (v < mn) mn = v; }
        gn[s] = mn;
        if (mn > mx) mx = mn;
      }
    }
    out.push(gn);
    g = gn;
    if (mx === 0) { for (let k = r + 1; k <= R; k++) out.push(gn); break; }
  }
  return out;
}

function buildPruning() {
  twistSlice = bfsPair(twistMove, 2187, sliceMove, 495, 0, 0, ALL18);
  flipSlice = bfsPair(flipMove, 2048, sliceMove, 495, 0, 0, ALL18);
  lap('p1 small');
  flipTwist = bfsPair(twistMove, 2187, flipMove, 2048, 0, 0, ALL18, 10);
  lap('flipTwist');
  subsetTwist = bfsPair(csMove, 28, twistMove, 2187, 0, 0, ALL18);
  subsetFlip = bfsPair(csMove, 28, flipMove, 2048, 0, 0, ALL18);
  sliceURtoUL = bfsPair(urtoulMove, 1320, sliceMove, 495, 0, 0, ALL18);
  sliceUBtoDF = bfsPair(ubtodfMove, 1320, sliceMove, 495, 114, 0, ALL18);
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
  cornerSliceK = 0;
  for (let cp = 0; cp < 40320; cp++) for (let m = 0; m < 18; m++) {
    const dd = Math.abs(cornerSliceMin[cornerMove[cp * 18 + m]] - cornerSliceMin[cp]);
    if (dd > cornerSliceK) cornerSliceK = dd;
  }
  dist2e6 = bfsPair(urtoulMove, 1320, ubtodfMove, 1320, 0, 114, MOVES2);
  edge6Phase2 = relaxPair(Uint8Array.from(dist2e6), urtoulMove, 1320, ubtodfMove, 1320);
  lap('edge6');
  dist2urf = bfsSingle(urfMove, 20160, MOVES2);
  urfPhase2 = relaxSingle(Uint8Array.from(dist2urf), urfMove, 20160);
  lap('urfPhase2');
  ballC = ballMinSingle(cornerMove, 40320, cornerSliceMin, 15);
  ballU = ballMinSingle(urfMove, 20160, dist2urf, 15);
  ballE = ballMinPair(urtoulMove, 1320, ubtodfMove, 1320, dist2e6, 10);
  lap('ball bounds');
}

// ---- phase-2 meet-in-the-middle: BFS from solved over phase-2 moves to depth D ----
// Packed solving sequence: v = len * 32^len + sum((seq[i]+1) * 32^i).
const MITM_D = 7;
let mitmKeys, mitmSp, mitmVals, mitmMask, mitmCount = 0;
const POW32 = [1, 32, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368, 1099511627776, 35184372088832];
const INV_MOVE = new Int8Array(18);
for (let m = 0; m < 18; m++) INV_MOVE[m] = ((m / 3) | 0) * 3 + (2 - (m % 3));
function mitmSlot(keyCE, sp) {
  return (Math.imul(keyCE, 2654435761) ^ Math.imul(sp + 1, 40503)) & mitmMask;
}
function buildMitm() {
  const CAP = 1 << 24;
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
  let fCp = new Int32Array(cap), fEp = new Int32Array(cap), fSp = new Uint8Array(cap), fLast = new Int8Array(cap), fVal = new Float64Array(cap);
  let nCp = new Int32Array(cap), nEp = new Int32Array(cap), nSp = new Uint8Array(cap), nLast = new Int8Array(cap), nVal = new Float64Array(cap);
  let fn = 1;
  fCp[0] = 0; fEp[0] = 0; fSp[0] = 0; fLast[0] = 6; fVal[0] = 0;
  insert(0, 0, 0);
  for (let d = 0; d < MITM_D; d++) {
    let nn = 0;
    const headVal = (d + 1) * POW32[d + 1];
    for (let i = 0; i < fn; i++) {
      const cp = fCp[i], ep = fEp[i], sp = fSp[i], last = fLast[i], val = fVal[i];
      const base = val - d * POW32[d];
      const cp18 = cp * 18, ep18 = ep * 18, sp18 = sp * 18;
      const moves = NEXT2[last];
      for (let j = 0; j < moves.length; j++) {
        const m = moves[j];
        const cp2 = cornerMove[cp18 + m], ep2 = edgeMove[ep18 + m], sp2 = slicePermMove[sp18 + m];
        const val2 = headVal + INV_MOVE[m] + 1 + 32 * base;
        if (insert(cp2 * 40320 + ep2, sp2, val2)) {
          if (nn === cap) {
            cap *= 2;
            const g = (a, C) => { const b = new C(cap); b.set(a); return b; };
            nCp = g(nCp, Int32Array); nEp = g(nEp, Int32Array); nSp = g(nSp, Uint8Array); nLast = g(nLast, Int8Array); nVal = g(nVal, Float64Array);
          }
          nCp[nn] = cp2; nEp[nn] = ep2; nSp[nn] = sp2; nLast[nn] = (m / 3) | 0; nVal[nn] = val2; nn++;
        }
      }
    }
    const t1 = fCp; fCp = nCp; nCp = t1;
    const t2 = fEp; fEp = nEp; nEp = t2;
    const t3 = fSp; fSp = nSp; nSp = t3;
    const t4 = fLast; fLast = nLast; nLast = t4;
    const t5 = fVal; fVal = nVal; nVal = t5;
    fn = nn;
    DEBUG('mitm depth', d + 1, 'frontier', fn, 'total', mitmCount);
  }
}
function mitmLookup(cp, ep, sp) {
  const keyCE = cp * 40320 + ep;
  let s = mitmSlot(keyCE, sp);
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
function totalLB(twist, flip, slice, cp, urf, u1, u2, cs) {
  let b = twistSlice[twist * 495 + slice];
  const b2 = flipSlice[flip * 495 + slice]; if (b2 > b) b = b2;
  const b3 = flipTwist[twist * 2048 + flip]; if (b3 > b) b = b3;
  const b5 = cornerDistAll[cp]; if (b5 > b) b = b5;
  const b6 = sliceURtoUL[u1 * 495 + slice]; if (b6 > b) b = b6;
  const b7 = sliceUBtoDF[u2 * 495 + slice]; if (b7 > b) b = b7;
  const b8 = edge6Phase2[u1 * 1320 + u2]; if (b8 > b) b = b8;
  const b9 = urfPhase2[urf]; if (b9 > b) b = b9;
  const b10 = subsetTwist[cs * 2187 + twist]; if (b10 > b) b = b10;
  const b11 = subsetFlip[cs * 2048 + flip]; if (b11 > b) b = b11;
  return b;
}
function ballLB(rem, cp, urf, u1, u2) {
  let b = ballC[rem][cp];
  const bu = ballU[rem][urf]; if (bu > b) b = bu;
  if (rem <= 10) { const be = ballE[rem][u1 * 1320 + u2]; if (be > b) b = be; }
  return b;
}
function dist1(twist, flip, slice) {
  let b = twistSlice[twist * 495 + slice];
  const b2 = flipSlice[flip * 495 + slice]; if (b2 > b) b = b2;
  const b3 = flipTwist[twist * 2048 + flip]; if (b3 > b) b = b3;
  return b;
}

// ---- search state ----
const path1 = new Int8Array(24);
const path2 = new Int8Array(48);
let curCube = null, curOrient = null, curNodes = 0, curSliceEnd = 0, sliceAbort = false, curEffBest = 32;
let p2sub = 0, p2Abort = false, p2SubcapLimit = 40000;
let statP1Nodes = 0, statP2Nodes = 0, statEndpoints = 0, statP2Aborts = 0, statP2Quick = 0, statImprovements = 0;
let lastFoundTotal = 0;
const P2_SUBCAP = 12000;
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
const epScratch = new Int32Array(12);
// Builds merged candidate (phase1 path + phase2 path + optional MITM tail); records it if it beats best.
// Returns merged length.
function recordCandidate(L1, depth2, mitmLen) {
  let n = 0;
  for (let i = 0; i < L1; i++) candBuf[n++] = path1[i];
  for (let i = 0; i < depth2; i++) candBuf[n++] = path2[i];
  for (let i = 0; i < mitmLen; i++) candBuf[n++] = mitmSeq[i];
  const merged = mergeSeq(candBuf, n);
  if (merged.length < curOrient.bestFound) curOrient.bestFound = merged.length;
  if (merged.length < curCube.bestLen) {
    lastFoundTotal = merged.length;
    curCube.bestLen = merged.length;
    curCube.best = transformMoves(merged, curOrient);
    curEffBest = Math.min(curCube.target + 1, curCube.bestLen);
  }
  return merged.length;
}
function transformMoves(moves, orient) {
  let seq = moves;
  if (orient.invFlag) {
    seq = [];
    for (let i = moves.length - 1; i >= 0; i--) { const m = moves[i]; seq.push(INV_MOVE[m]); }
  }
  const fb = orient.faceBack;
  return seq.map((m) => fb[(m / 3) | 0] * 3 + (m % 3));
}

// Phase-2 DFS at limit = cap (first improving solution wins), MITM exact finish, children by LB.
function phase2DFS(depth, cp, ep, sp, last, cap, L1) {
  curNodes++;
  statP2Nodes++;
  if (curNodes > curSliceEnd) { sliceAbort = true; return false; }
  if (++p2sub > p2SubcapLimit) { p2Abort = true; return false; }
  if (depth > cap) return false;
  const lb = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  if (lb === 0) { const before = curCube.bestLen; recordCandidate(L1, depth, 0); return curCube.bestLen < before; }
  if (depth + lb - 1 > cap) return false;
  const packed = mitmLookup(cp, ep, sp);
  if (packed >= 0) {
    const ml = mitmDecode(packed);
    const before = curCube.bestLen;
    const mergedLen = recordCandidate(L1, depth, ml);
    return mergedLen < before;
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
    if (depth + 1 + score[k] - 1 > cap) continue;
    path2[depth] = cM[k];
    if (phase2DFS(depth + 1, cC[k], cE[k], cS[k], (cM[k] / 3) | 0, cap, L1)) return true;
    if (sliceAbort || p2Abort) return false;
  }
  return false;
}
// Returns 1 = improving solution recorded (exact unknown), 0 = completed without improvement,
// -1 = aborted. A single DFS at limit cap-1 (with merge-aware acceptance) finds an improving
// phase-2 continuation when one exists; LB ordering plus the MITM exact finish make the first
// solution found exact or near it. A found endpoint is retried at a smaller cap later.
function solvePhase2(cp, ep, sp, last, cap, L1) {
  p2sub = 0;
  p2Abort = false;
  if (curCube.best === null) {
    p2SubcapLimit = 40000;
    const lb2 = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
    for (let limit = lb2; limit <= cap; limit++) {
      const found = phase2DFS(0, cp, ep, sp, last, limit, L1);
      if (sliceAbort || p2Abort) return -1;
      if (found) return 1;
    }
    return 0;
  }
  p2SubcapLimit = P2_SUBCAP;
  const lb2 = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  let limit = cap - 1;
  let foundAny = false;
  let completed = false;
  while (limit >= lb2 - 1) {
    const found = phase2DFS(0, cp, ep, sp, last, limit, L1);
    if (sliceAbort) return -1;
    if (p2Abort) return foundAny ? 1 : -1;
    if (!found) { completed = true; break; }
    foundAny = true;
    limit = lastFoundTotal - L1 - 1;
  }
  if (foundAny) return completed ? 2 : 1;
  return 0;
}

// ---- phase-1 level search ----
// Resumable iterative DFS per exact phase-1 length L1. Levels take turns in node slices, and
// each level runs in passes with a different deterministic child ordering per pass, so different
// subtrees are dived into first while the endpoint memo keeps phase-2 work from repeating.
function makeLevel(L1, orient) {
  const lv = {
    L1, sp: 1, done: false, clean: true, doneAtEffBest: 99, seed: 0, passNodes: 0,
    fTwist: new Int32Array(24), fFlip: new Int32Array(24), fSlice: new Int32Array(24), fCp: new Int32Array(24),
    fUrf: new Int32Array(24), fU1: new Int32Array(24), fU2: new Int32Array(24), fCs: new Int32Array(24),
    fLast: new Int32Array(24), fIdx: new Int32Array(24), fN: new Int32Array(24), fMove: new Int32Array(24), fLB: new Int32Array(24),
    epSt: new Int32Array(24 * 12),
    cTwist: new Int32Array(24 * 18), cFlip: new Int32Array(24 * 18), cSlice: new Int32Array(24 * 18), cCp: new Int32Array(24 * 18),
    cUrf: new Int32Array(24 * 18), cU1: new Int32Array(24 * 18), cU2: new Int32Array(24 * 18), cCs: new Int32Array(24 * 18),
    cMove: new Int32Array(24 * 18), cOrd: new Int32Array(24 * 18), cScore: new Int32Array(24 * 18), cLB: new Int32Array(24 * 18),
  };
  for (let i = 0; i < 12; i++) lv.epSt[i] = orient.ep0[i];
  lv.fTwist[0] = orient.twist0; lv.fFlip[0] = orient.flip0; lv.fSlice[0] = orient.slice0; lv.fCp[0] = orient.cp0;
  lv.fUrf[0] = orient.urf0; lv.fU1[0] = orient.u10; lv.fU2[0] = orient.u20; lv.fCs[0] = orient.cs0; lv.fLast[0] = 6; lv.fIdx[0] = -1;
  lv.fLB[0] = Math.max(orient.lbRoot, L1 + ballLB(Math.min(L1, 15), orient.cp0, orient.urf0, orient.u10, orient.u20));
  return lv;
}

function processEndpoint(lv, d) {
  if (d > 0 && IN2[lv.fMove[d - 1]]) return;
  const cp = lv.fCp[d];
  const cap = curEffBest - d;
  if (cap < 0) return;
  const eb = d * 12;
  const epc = rankLehmer(lv.epSt, 8, eb);
  const spc = rankLehmer(lv.epSt, 4, eb + 8);
  const lb2 = Math.max(cornerSlice[cp * 24 + spc], edgeSlice[epc * 24 + spc]);
  const key = (cp * 40320 + epc) * 24 + spc;
  if (lb2 > cap) { curOrient.memo.set(key, cap); return; }
  const mv = curOrient.memo.get(key);
  const canTry = mv === undefined || (mv >= 0 && cap > mv) || (mv < 0 && cap < -mv - 1);
  if (!canTry) return;
  for (let i = 0; i < d; i++) path1[i] = lv.fMove[i];
  statEndpoints++;
  const r = solvePhase2(cp, epc, spc, d === 0 ? 6 : (lv.fMove[d - 1] / 3) | 0, cap, d);
  if (r < 0) { curOrient.memo.set(key, -(cap + 1)); lv.clean = false; statP2Aborts++; }
  else if (r === 1) { curOrient.memo.set(key, -cap); lv.clean = false; statImprovements++; }
  else { curOrient.memo.set(key, cap); if (r === 2) statImprovements++; }
}

const PASS_CAP = 600000;
function runLevel(lv, lvlEnd) {
  const L1 = lv.L1;
  while (lv.sp > 0) {
    if (lv.passNodes >= PASS_CAP) {
      lv.sp = 1;
      lv.fIdx[0] = -1;
      lv.seed++;
      lv.passNodes = 0;
      if (curNodes >= lvlEnd) return;
    }
    const d = lv.sp - 1;
    if (lv.fIdx[d] === -1) {
      if (curNodes >= lvlEnd) return;
      curNodes++;
      lv.passNodes++;
      statP1Nodes++;
      const twist = lv.fTwist[d], flip = lv.fFlip[d], slice = lv.fSlice[d], cp = lv.fCp[d];
      const rem = L1 - d;
      if (d + lv.fLB[d] >= curEffBest) { lv.sp--; continue; }
      if (rem === 0) {
        processEndpoint(lv, d);
        if (sliceAbort) return;
        lv.sp--;
        continue;
      }
      const urf = lv.fUrf[d], u1 = lv.fU1[d], u2 = lv.fU2[d], cs = lv.fCs[d];
      const next = NEXT1[lv.fLast[d]];
      const b = d * 18;
      const t18 = twist * 18, f18 = flip * 18, s18 = slice * 18, cp18 = cp * 18, u18 = urf * 18, u118 = u1 * 18, u218 = u2 * 18, cs18 = cs * 18;
      const rem1 = rem - 1;
      let cnt = 0;
      for (let k = 0; k < next.length; k++) {
        const m = next[k];
        const ct = twistMove[t18 + m], cf = flipMove[f18 + m], cslice = sliceMove[s18 + m];
        const d1c = dist1(ct, cf, cslice);
        if (d1c > rem1) continue;
        const cc = cornerMove[cp18 + m], cu = urfMove[u18 + m], c1v = urtoulMove[u118 + m], c2v = ubtodfMove[u218 + m], csv = csMove[cs18 + m];
        let lbc = d1c;
        const v2 = cornerDistAll[cc]; if (v2 > lbc) lbc = v2;
        const v3 = sliceURtoUL[c1v * 495 + cslice]; if (v3 > lbc) lbc = v3;
        const v4 = sliceUBtoDF[c2v * 495 + cslice]; if (v4 > lbc) lbc = v4;
        const v5 = edge6Phase2[c1v * 1320 + c2v]; if (v5 > lbc) lbc = v5;
        const v6 = urfPhase2[cu]; if (v6 > lbc) lbc = v6;
        const v7 = subsetTwist[csv * 2187 + ct]; if (v7 > lbc) lbc = v7;
        const v8 = subsetFlip[csv * 2048 + cf]; if (v8 > lbc) lbc = v8;
        const ballVal = ballLB(rem1, cc, cu, c1v, c2v);
        const ballBound = rem1 + ballVal;
        if (ballBound > lbc) lbc = ballBound;
        if (d + 1 + lbc >= curEffBest) continue;
        let score;
        if (rem1 === 0) {
          const q = moveEp[m];
          const eb = d * 12;
          const epTmp = epScratch;
          for (let i = 0; i < 12; i++) epTmp[i] = lv.epSt[eb + q[i]];
          const epc = rankLehmer(epTmp, 8, 0);
          const spc = rankLehmer(epTmp, 4, 8);
          const lb2 = Math.max(cornerSlice[cc * 24 + spc], edgeSlice[epc * 24 + spc]);
          if (lb2 > curEffBest - L1) continue;
          score = lb2 * 64;
        } else {
          const est = d1c + ballVal;
          const hsh = (Math.imul(ct, 73856093) ^ Math.imul(cf, 19349663) ^ Math.imul(cslice, 83492791) ^ Math.imul(cc, 2971215073) ^ Math.imul(lv.seed + 1, 2654435761)) >>> 0;
          score = est * 4096 + lbc * 64 + (hsh % 40) + d1c;
        }
        const j = b + cnt;
        lv.cTwist[j] = ct; lv.cFlip[j] = cf; lv.cSlice[j] = cslice; lv.cCp[j] = cc; lv.cUrf[j] = cu; lv.cU1[j] = c1v; lv.cU2[j] = c2v; lv.cCs[j] = csv;
        lv.cMove[j] = m;
        lv.cLB[j] = lbc;
        lv.cScore[j] = score;
        lv.cOrd[j] = cnt;
        cnt++;
      }
      for (let i = 1; i < cnt; i++) {
        const v = lv.cOrd[b + i], sv = lv.cScore[b + v];
        let j = i - 1;
        while (j >= 0 && lv.cScore[b + lv.cOrd[b + j]] > sv) { lv.cOrd[b + j + 1] = lv.cOrd[b + j]; j--; }
        lv.cOrd[b + j + 1] = v;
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
      const q = moveEp[m];
      const eb = d * 12, nb = (d + 1) * 12;
      for (let i = 0; i < 12; i++) lv.epSt[nb + i] = lv.epSt[eb + q[i]];
      const nd = d + 1;
      lv.fTwist[nd] = lv.cTwist[b + k]; lv.fFlip[nd] = lv.cFlip[b + k]; lv.fSlice[nd] = lv.cSlice[b + k];
      lv.fCp[nd] = lv.cCp[b + k]; lv.fUrf[nd] = lv.cUrf[b + k]; lv.fU1[nd] = lv.cU1[b + k]; lv.fU2[nd] = lv.cU2[b + k]; lv.fCs[nd] = lv.cCs[b + k]; lv.fLB[nd] = lv.cLB[b + k];
      lv.fLast[nd] = (m / 3) | 0; lv.fIdx[nd] = -1;
      lv.sp++;
      continue;
    }
    lv.sp--;
  }
  lv.done = true;
  lv.doneAtEffBest = curEffBest;
}

function makeOrient(cube, st, invFlag, faceBack) {
  const twist0 = twistGet(st.co), flip0 = flipGet(st.eo), slice0 = sliceGet(st.ep);
  const cp0 = rankPerm(st.cp, 8), urf0 = urfGet(st.cp), u10 = edge3Get(st.ep, 0), u20 = edge3Get(st.ep, 3), cs0 = csGet(st.cp);
  const orient = {
    cube, st, invFlag, faceBack, twist0, flip0, slice0, cp0, urf0, u10, u20, cs0,
    ep0: Int32Array.from(st.ep),
    d1min: dist1(twist0, flip0, slice0),
    lbRoot: totalLB(twist0, flip0, slice0, cp0, urf0, u10, u20, cs0),
    levels: new Map(), memo: new Map(), proven: false, nodes: 0, bestFound: 99, stalledAtEffBest: -1,
  };
  return orient;
}

const LEVEL_SLICE = 40000;
function runOrient(orient, slice) {
  curCube = orient.cube;
  curOrient = orient;
  curNodes = 0;
  curSliceEnd = slice;
  sliceAbort = false;
  curEffBest = Math.min(curCube.target + 1, curCube.bestLen);
  if (orient.lbRoot >= curEffBest) { orient.proven = true; return 0; }
  const L1max = Math.min(15, orient.d1min + 5);
  let anyActive = true;
  while (curNodes < curSliceEnd && anyActive) {
    anyActive = false;
    for (let L = orient.d1min; L <= L1max; L++) {
      if (L >= curEffBest) break;
      if (L + ballLB(Math.min(L, 15), orient.cp0, orient.urf0, orient.u10, orient.u20) >= curEffBest) continue;
      let lv = orient.levels.get(L);
      if (lv && lv.done) {
        if (curEffBest > lv.doneAtEffBest || (!lv.clean && curEffBest < lv.doneAtEffBest)) { lv = makeLevel(L, orient); orient.levels.set(L, lv); }
        else continue;
      }
      if (!lv) { lv = makeLevel(L, orient); orient.levels.set(L, lv); }
      const lvlSlice = L <= orient.d1min + 3 ? LEVEL_SLICE : LEVEL_SLICE >> 1;
      runLevel(lv, Math.min(curSliceEnd, curNodes + lvlSlice));
      if (!lv.done) anyActive = true;
      if (sliceAbort || curNodes >= curSliceEnd) break;
    }
  }
  orient.nodes += curNodes;
  let clean = true;
  for (let L = orient.d1min; L <= L1max && L < curEffBest; L++) {
    if (L + ballLB(Math.min(L, 15), orient.cp0, orient.urf0, orient.u10, orient.u20) >= curEffBest) continue;
    const lv = orient.levels.get(L);
    if (!lv || !lv.done || !lv.clean) { clean = false; break; }
  }
  if (clean) orient.proven = true;
  return curNodes;
}

// Target bookkeeping: the search focuses on beating cube.target; when every orientation proves
// no solution <= target exists, the target rises; when a solution lands, it drops below it.

function refreshCubeTarget(cube) {
  if (cube.bestLen <= cube.globalLB) { cube.done = true; return; }
  if (cube.bestLen < cube.targetBaseBest) {
    cube.targetBaseBest = cube.bestLen;
    cube.target = Math.max(cube.globalLB, cube.bestLen - 2);
    for (const o of cube.orients) o.stalledAtEffBest = -1;
  }
  if (cube.orients.every((o) => o.proven)) {
    if (cube.target >= cube.bestLen - 1) cube.done = true;
    else {
      cube.target++;
      for (const o of cube.orients) { o.proven = false; o.stalledAtEffBest = -1; }
    }
  }
}

// Classic Kociemba fallback: guarantees an incumbent for any cube.
function fallbackSolve(cube) {
  const orient = cube.orients[0];
  curCube = cube;
  curOrient = orient;
  curSliceEnd = Infinity;
  sliceAbort = false;
  const st = orient.st;
  for (let L1 = orient.d1min; L1 <= 16 && cube.best === null; L1++) {
    const dfs = (d, twist, flip, slice, cp, last, epA) => {
      if (cube.best !== null) return true;
      if (dist1(twist, flip, slice) > L1 - d) return false;
      if (d === L1) {
        const epc = rankLehmer(epA, 8, 0), spc = rankLehmer(epA, 4, 8);
        p2sub = 0; p2Abort = false;
        const savedCap = P2_SUBCAP;
        const found = phase2DFS2(0, cp, epc, spc, last, 30, L1);
        return found;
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
}
function phase2DFS2(depth, cp, ep, sp, last, cap, L1) {
  const lb = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  if (lb === 0) { recordCandidate(L1, depth, 0); return true; }
  if (depth + lb > cap) return false;
  const packed = mitmLookup(cp, ep, sp);
  if (packed >= 0) {
    const ml = mitmDecode(packed);
    if (depth + ml <= cap) { recordCandidate(L1, depth, ml); return true; }
    return false;
  }
  for (const m of NEXT2[last]) {
    path2[depth] = m;
    if (phase2DFS2(depth + 1, cornerMove[cp * 18 + m], edgeMove[ep * 18 + m], slicePermMove[sp * 18 + m], (m / 3) | 0, cap, L1)) return true;
  }
  return false;
}

// ---- main ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const GLOBAL_BUDGET = parseInt(process.env.RUBIK_BUDGET ?? '', 10) || 12500000;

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
  const cube = { id, bestLen: 99, best: null, orients: [], globalLB: 0, target: 31, targetBaseBest: 99, done: false };
  for (let axis = 0; axis < 3; axis++) {
    const stRot = axis === 0 ? st : parseCube(rotateFacelets(text, axis));
    cube.orients.push(makeOrient(cube, stRot, false, ROT[axis].faceBack));
    cube.orients.push(makeOrient(cube, invertState(stRot), true, ROT[axis].faceBack));
  }
  cube.orients.forEach((o, i) => { o.idx = cubes.length * 6 + i; });
  cube.globalLB = Math.max(...cube.orients.map((o) => o.lbRoot));
  cubes.push(cube);
}
lap('parsed');

let totalNodes = 0;
// Phase A: short slices round-robin over cubes and orientations until every cube has an
// incumbent and every orientation has been seeded once.
{
  const A_SLICE = 40000;
  const aBudget = Math.floor(GLOBAL_BUDGET * 0.25);
  let usedA = 0;
  for (let round = 0; round < 16 && usedA < aBudget; round++) {
    let pending = false;
    for (let oi = 0; oi < 6; oi++) {
      for (const cube of cubes) {
        const orient = cube.orients[oi];
        if (cube.best !== null && orient.nodes > 0) continue;
        pending = true;
        if (usedA >= aBudget) break;
        const n = runOrient(orient, A_SLICE);
        usedA += n;
        totalNodes += n;
      }
      if (usedA >= aBudget) break;
    }
    if (!pending) break;
  }
  for (const cube of cubes) {
    if (cube.best === null) fallbackSolve(cube);
    refreshCubeTarget(cube);
  }
}
lap('phase A');
// Phase B: spend the rest where the gap to the target (weighted by marginal score gain) is largest.
{
  const B_SLICE = 200000;
  let remaining = GLOBAL_BUDGET - totalNodes;
  while (remaining > 0) {
    let pickCube = null, pickOrient = null, pickScore = 0;
    for (const cube of cubes) {
      if (cube.done) continue;
      const effBest = Math.min(cube.target + 1, cube.bestLen);
      const w = 1 / (cube.bestLen * cube.bestLen);
      for (const orient of cube.orients) {
        if (orient.proven) continue;
        if (orient.stalledAtEffBest === effBest) continue;
        const gap = effBest - orient.lbRoot;
        if (gap <= 0) continue;
        let score = gap * gap * w / (1 + orient.nodes / 1000000);
        if (orient.bestFound === cube.bestLen) score *= 1.6;
        if (orient.nodes < 150000) score *= 3;
        else if (orient.bestFound > cube.bestLen + 1) score *= 0.15;
        if (score > pickScore) { pickScore = score; pickCube = cube; pickOrient = orient; }
      }
    }
    if (!pickOrient) break;
    const n = runOrient(pickOrient, Math.min(B_SLICE, remaining));
    remaining -= n;
    totalNodes += n;
    if (n === 0) pickOrient.stalledAtEffBest = Math.min(pickCube.target + 1, pickCube.bestLen);
    refreshCubeTarget(pickCube);
  }
}
for (const cube of cubes) DEBUG(cube.id, 'best', cube.bestLen, 'lb', cube.globalLB, 'target', cube.target, 'done', cube.done, 'orientNodes', cube.orients.map((o) => o.nodes).join(','));
DEBUG('totalNodes', totalNodes, 'p1', statP1Nodes, 'p2', statP2Nodes, 'endpoints', statEndpoints, 'aborts', statP2Aborts, 'quick', statP2Quick, 'improvements', statImprovements);
lap('search done');

for (const cube of cubes) {
  mkdirSync(join(O, cube.id), { recursive: true });
  writeFileSync(join(O, cube.id, 'solution.txt'), (cube.best ?? []).map(moveName).join(' ') + '\n');
}
