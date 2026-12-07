// Two-phase Rubik's Cube solver in C, compiled to WebAssembly.
// Build: clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry -Wl,--export-memory -Wl,--strip-all solver.c -o solver.wasm
// Phase 1 drives twist/flip/slice to the subgroup <U,D,R2,F2,L2,B2>; phase 2 finishes inside it.
// The search dives each phase-1 length with lean nodes (twist/flip/slice/corner/edge-triple
// coordinates plus the tracked edge permutation): children are pruned by dist1 and ball
// bounds, ordered by dist1*8 + ball + seeded noise, and the last two levels use exact
// endpoint bounds from the tracked edges. Per-level node caps abort a dive and later passes
// re-dive it with a new noise seed; with the shipped caps the shallow and mid levels run to
// completion and only the deepest levels sample. Bounds: coordinate pruning tables
// (twist/flip/slice pairs), corner/edge ball bounds, and edge-triple relaxations (fE, pdbSU).
// Endpoints are finished exactly by phase-2 IDA* with an unrestricted meet-in-the-middle
// table (depth 8), memoised across passes.
// Premove sampling: each orientation also tries canonical prefixes of length 1..4 applied to
// the cube before the two-phase search. Candidates are ranked by prefix length plus the
// premoved cube's root lower bound, quick-solved with a small node cap at the shortest
// phase-1 lengths, and the best twenty keep resumable deep searches that share the parent
// orientation's endpoint memo. Totals merge the prefix seam exactly.
// Stage 8 adds a lean exhaustive level enumerator (enumDir): iterative DFS over one
// phase-1 length with dist1 + corner-ball pruning, exact endpoint lb2 filtering and
// penultimate ordering, seeded-noise child ordering, and a stack that persists across
// budget slices so each level enumerates exactly once. The loader drives it with the
// concentrated allocation, then finishes with enumeration sweeps (L13 breadth caps,
// L13 completions, capped L14 breadth). Search budgets count nodes, never the clock,
// so runs are deterministic.
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;

void *memset(void *d, int c, unsigned long n){ unsigned char *p=(unsigned char*)d; while(n--) *p++=(unsigned char)c; return d; }
void *memcpy(void *d, const void *s, unsigned long n){ unsigned char *p=(unsigned char*)d; const unsigned char *q=(const unsigned char*)s; while(n--) *p++=*q++; return d; }

// ---- bump allocator over wasm linear memory ----
extern unsigned char __heap_base;
static unsigned char *bumpPtr = 0;
static void *alloc(unsigned n){
  if(!bumpPtr) bumpPtr = &__heap_base;
  unsigned char *p = bumpPtr;
  bumpPtr += (n + 15) & ~15u;
  unsigned need = (unsigned)(bumpPtr - (unsigned char*)0);
  unsigned pages = (need + 65535) / 65536;
  unsigned cur = __builtin_wasm_memory_size(0);
  if(pages > cur) __builtin_wasm_memory_grow(0, pages - cur);
  return p;
}
static unsigned char *allocMark(void){ if(!bumpPtr) bumpPtr = &__heap_base; return bumpPtr; }
static void allocReset(unsigned char *m){ bumpPtr = m; }

// ---- cubie model ----
// Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
// Face turns U,R,F,D,L,B as [cp, co, ep, eo]: new[i] = old[perm[i]], orientation added.
static const u8 BCP[6][8] = {{3,0,1,2,4,5,6,7},{4,1,2,0,7,5,6,3},{1,5,2,3,0,4,6,7},{0,1,2,3,5,6,7,4},{0,2,6,3,4,1,5,7},{0,1,3,7,4,5,2,6}};
static const u8 BCO[6][8] = {{0,0,0,0,0,0,0,0},{2,0,0,1,1,0,0,2},{1,2,0,0,2,1,0,0},{0,0,0,0,0,0,0,0},{0,1,2,0,0,2,1,0},{0,0,1,2,0,0,2,1}};
static const u8 BEP[6][12] = {{3,0,1,2,4,5,6,7,8,9,10,11},{8,1,2,3,11,5,6,7,4,9,10,0},{0,9,2,3,4,8,6,7,1,5,10,11},{0,1,2,3,5,6,7,4,8,9,10,11},{0,1,10,3,4,5,9,7,8,2,6,11},{0,1,2,11,4,5,6,10,8,9,3,7}};
static const u8 BEO[6][12] = {{0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},{0,1,0,0,0,1,0,0,1,1,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,1,0,0,0,1,0,0,1,1}};
static const u8 CFACE[8][3] = {{8,9,20},{6,18,38},{0,36,47},{2,45,11},{29,26,15},{27,44,24},{33,53,42},{35,17,51}};
static const u8 EFACE[12][2] = {{5,10},{7,19},{3,37},{1,46},{32,16},{28,25},{30,43},{34,52},{23,12},{21,41},{50,39},{48,14}};
static const char CCN[8][4] = {"URF","UFL","ULB","UBR","DFR","DLF","DBL","DRB"};
static const char ECN[12][3] = {"UR","UF","UL","UB","DR","DF","DL","DB","FR","FL","BL","BR"};

static const int FACT[13] = {1,1,2,6,24,120,720,5040,40320,362880,3628800,39916800,479001600};
static int CNK[13][13];

static int rankPerm(const u8 *p, int n){
  int r = 0; unsigned mask = 0;
  for(int i = 0; i < n; i++){ int v = p[i]; r = r * (n - i) + (v - __builtin_popcount(mask & ((1u << v) - 1))); mask |= 1u << v; }
  return r;
}
static int rankLehmer(const u8 *p, int n, int off){
  int r = 0;
  for(int i = 0; i < n; i++){ int c = 0; for(int j = i + 1; j < n; j++) if(p[off + j] < p[off + i]) c++; r = r * (n - i) + c; }
  return r;
}
// Endpoint coordinates from the tracked edge permutation, popcount-ranked (the same
// Lehmer ranks rankLehmer computes, in linear instead of quadratic time). Valid at G1
// endpoints, where ep[0..8) permutes 0..7 and ep[8..12) permutes 8..11.
static int rankEp8(const u8 *ep){
  int r = 0; unsigned mask = 0;
  for(int i = 0; i < 8; i++){ int v = ep[i]; r = r * (8 - i) + (v - __builtin_popcount(mask & ((1u << v) - 1))); mask |= 1u << v; }
  return r;
}
static int rankSp4(const u8 *ep){
  int r = 0; unsigned mask = 0;
  for(int i = 0; i < 4; i++){ int v = ep[8 + i] - 8; r = r * (4 - i) + (v - __builtin_popcount(mask & ((1u << v) - 1))); mask |= 1u << v; }
  return r;
}
static void unrankPerm(int r, int n, u8 *out, int off){
  unsigned avail = (1u << n) - 1;
  for(int i = 0; i < n; i++){
    int f = FACT[n - 1 - i]; int c = r / f; r -= c * f;
    for(int v = 0; v < n; v++) if(avail & (1u << v)){ if(c == 0){ out[off + i] = v; avail ^= 1u << v; break; } c--; }
  }
}
static int twistGet(const u8 *co){ int v = 0; for(int i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
static int flipGet(const u8 *eo){ int v = 0; for(int i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
static int sliceGet(const u8 *ep){
  int r = 0, k = 0;
  for(int i = 0; i < 12; i++) if(ep[i] >= 8){ k++; r += CNK[i][k]; }
  return 494 - r;
}
static int edge3Get(const u8 *ep, int start){
  int sr = 0, k = 0; u8 seq[3];
  for(int i = 0; i < 12; i++) if(ep[i] >= start && ep[i] <= start + 2){ sr += CNK[i][k + 1]; seq[k] = ep[i] - start; k++; }
  return sr * 6 + rankPerm(seq, 3);
}
static void edge3Set(u8 *ep, int start, int v){
  int sr = v / 6; int pos[3];
  for(int k = 3; k >= 1; k--){ int x = k - 1; while(CNK[x + 1][k] <= sr) x++; pos[k - 1] = x; sr -= CNK[x][k]; }
  u8 seq[3]; unrankPerm(v % 6, 3, seq, 0);
  unsigned used = 0;
  for(int k = 0; k < 3; k++){ ep[pos[k]] = start + seq[k]; used |= 1u << pos[k]; }
  int c = 0;
  for(int i = 0; i < 12; i++) if(!(used & (1u << i))){ while(c >= start && c <= start + 2) c++; ep[i] = c++; }
}

// 6-edge subset coordinate: rank of the ordered positions of 6 tracked cubies (P(12,6)=665280),
// plus one orientation bit per tracked cubie. The same table serves both edge halves.
static const int F6[6] = {55440, 5040, 504, 56, 7, 1};
static int rankPos6(const u8 *pos){
  int r = 0; unsigned mask = 0;
  for(int i = 0; i < 6; i++){ int v = pos[i]; r += (v - __builtin_popcount(mask & ((1u << v) - 1))) * F6[i]; mask |= 1u << v; }
  return r;
}
static void unrankPos6(int r, u8 *pos){
  unsigned avail = 0xFFF;
  for(int i = 0; i < 6; i++){ int c = r / F6[i]; r -= c * F6[i]; for(int v = 0; v < 12; v++) if(avail & (1u << v)){ if(c == 0){ pos[i] = v; avail ^= 1u << v; break; } c--; } }
}
static int edgeSubGet(const u8 *ep, const u8 *eo, int base){
  u8 posOf[12];
  for(int i = 0; i < 12; i++) posOf[ep[i]] = i;
  u8 pos[6]; int ori = 0;
  for(int j = 0; j < 6; j++){
    int p = posOf[base + j];
    pos[j] = p;
    if(eo[p]) ori |= 1 << j;
  }
  return rankPos6(pos) * 64 + ori;
}

// ---- move tables ----
static const u8 MOVES2[10] = {0,1,2,4,7,9,10,11,13,16};
static u8 IN2[18];
static u8 INV_MOVE[18];
static u8 NEXT1[7][18], NEXT1N[7], NEXT2[7][10], NEXT2N[7];
static u8 moveEp[18][16];
#include <wasm_simd128.h>
// Permute a 12-byte edge permutation by move m with one vector shuffle.
// Sources and destinations are padded to 16 bytes; shuffle indices stay
// below 12, so the padding bytes are never read as data.
static inline void permEp16(u8 *dst, const u8 *src, int m){
  v128_t v = wasm_v128_load(src);
  v128_t idx = wasm_v128_load(moveEp[m]);
  wasm_v128_store(dst, wasm_i8x16_swizzle(v, idx));
}
static u16 *twistMove, *flipMove, *sliceMove, *cornerMove, *edgeMove, *slicePermMove, *urtoulMove, *ubtodfMove;
static u32 *rankTrans; static u8 *deltaBits;
static u8 moveDelta[18][12];
static u8 noiseTab[4096];

static void buildMoveTables(void){
  for(int n = 0; n <= 12; n++){ CNK[n][0] = 1; CNK[n][n] = 1; for(int k = 1; k < n; k++) CNK[n][k] = CNK[n-1][k-1] + CNK[n-1][k]; }
  for(int i = 0; i < 10; i++) IN2[MOVES2[i]] = 1;
  for(int m = 0; m < 18; m++) INV_MOVE[m] = (m / 3) * 3 + (2 - (m % 3));
  for(int last = 0; last < 7; last++){
    int n = 0;
    for(int f = 0; f < 6; f++){ if(last != 6 && (f == last || f == last - 3)) continue; for(int p = 0; p < 3; p++) NEXT1[last][n++] = f * 3 + p; }
    NEXT1N[last] = n;
    n = 0;
    for(int i = 0; i < 10; i++){ int m = MOVES2[i]; int f = m / 3; if(last == 6 || (f != last && f != last - 3)) NEXT2[last][n++] = m; }
    NEXT2N[last] = n;
  }
  u8 invP[18][12];
  for(int f = 0; f < 6; f++){
    u8 q[12], dlt[12];
    for(int i = 0; i < 12; i++){ q[i] = i; dlt[i] = 0; }
    for(int p = 0; p < 3; p++){
      u8 nq[12], nd[12];
      for(int i = 0; i < 12; i++){ nq[i] = q[BEP[f][i]]; nd[i] = dlt[BEP[f][i]] ^ BEO[f][i]; }
      for(int i = 0; i < 12; i++){ q[i] = nq[i]; dlt[i] = nd[i]; }
      int m = f * 3 + p;
      for(int i = 0; i < 12; i++){ moveEp[m][i] = q[i]; moveDelta[m][i] = dlt[i]; invP[m][q[i]] = i; }
    }
  }
  twistMove = alloc(2187 * 18 * 2); flipMove = alloc(2048 * 18 * 2); sliceMove = alloc(495 * 18 * 2);
  cornerMove = alloc(40320 * 18 * 2); edgeMove = alloc(40320 * 18 * 2); slicePermMove = alloc(24 * 18 * 2);
  urtoulMove = alloc(1320 * 18 * 2); ubtodfMove = alloc(1320 * 18 * 2);
  u8 w1c[8], w2c[8], w1e[12], w2e[12], co[8], cp[8], eo[12], ep[12];
  for(int v = 0; v < 2187; v++){
    int x = v, s = 0;
    for(int i = 6; i >= 0; i--){ co[i] = x % 3; s += co[i]; x /= 3; }
    co[7] = (3 - (s % 3)) % 3;
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 8; i++) w1c[i] = co[i];
      u8 *cur = w1c, *nxt = w2c;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 8; i++) nxt[i] = (cur[BCP[f][i]] + BCO[f][i]) % 3; twistMove[v*18+f*3+p] = twistGet(nxt); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 2048; v++){
    int s = 0;
    for(int i = 10; i >= 0; i--){ eo[i] = (v >> (10 - i)) & 1; s += eo[i]; }
    eo[11] = (2 - (s % 2)) % 2;
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = eo[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = (cur[BEP[f][i]] + BEO[f][i]) & 1; flipMove[v*18+f*3+p] = flipGet(nxt); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 495; v++){
    int r = 494 - v; int pos[4];
    for(int k = 4; k >= 1; k--){ int x = k - 1; while(CNK[x + 1][k] <= r) x++; pos[k - 1] = x; r -= CNK[x][k]; }
    unsigned mask = 0;
    for(int k = 0; k < 4; k++) mask |= 1u << pos[k];
    int u = 0, sl = 8;
    for(int i = 0; i < 12; i++) ep[i] = (mask & (1u << i)) ? sl++ : u++;
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = ep[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = cur[BEP[f][i]]; sliceMove[v*18+f*3+p] = sliceGet(nxt); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 40320; v++){
    unrankPerm(v, 8, cp, 0);
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 8; i++) w1c[i] = cp[i];
      u8 *cur = w1c, *nxt = w2c;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 8; i++) nxt[i] = cur[BCP[f][i]]; cornerMove[v*18+f*3+p] = rankPerm(nxt, 8); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 40320; v++){
    unrankPerm(v, 8, ep, 0);
    for(int i = 8; i < 12; i++) ep[i] = i;
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = ep[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = cur[BEP[f][i]]; edgeMove[v*18+f*3+p] = rankLehmer(nxt, 8, 0); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 24; v++){
    for(int i = 0; i < 8; i++) ep[i] = i;
    unrankPerm(v, 4, ep, 8);
    for(int i = 8; i < 12; i++) ep[i] += 8;
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = ep[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = cur[BEP[f][i]]; slicePermMove[v*18+f*3+p] = rankLehmer(nxt, 4, 8); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  for(int v = 0; v < 1320; v++){
    edge3Set(ep, 0, v);
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = ep[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = cur[BEP[f][i]]; urtoulMove[v*18+f*3+p] = edge3Get(nxt, 0); u8 *t = cur; cur = nxt; nxt = t; }
    }
    edge3Set(ep, 3, v);
    for(int f = 0; f < 6; f++){
      for(int i = 0; i < 12; i++) w1e[i] = ep[i];
      u8 *cur = w1e, *nxt = w2e;
      for(int p = 0; p < 3; p++){ for(int i = 0; i < 12; i++) nxt[i] = cur[BEP[f][i]]; ubtodfMove[v*18+f*3+p] = edge3Get(nxt, 3); u8 *t = cur; cur = nxt; nxt = t; }
    }
  }
  (void)invP;
  {
    u32 x = 22222u;
    for(int i = 0; i < 4096; i++){ x = x * 1664525u + 1013904223u; noiseTab[i] = (u8)(x >> 24); }
  }
}

// ---- pruning tables ----
static u8 *twistSlice, *flipSlice, *flipTwist, *cornerDistAll, *cornerSlice, *edgeSlice;
// Abstract phase-1 distances: absTF[twist][flip][dSlice] is the exact distance to the
// goal in the abstraction that keeps twist and flip exact and collapses slice to its
// own distance class (existential class transitions keep it a valid lower bound on
// the true phase-1 distance). It strictly dominates the pair tables whenever every
// shortest (twist,flip) path leaves the slice coordinate unsolved; absTS/absFS are the
// symmetric abstractions for the other coordinate pairs.
static u8 *absTF, *absTS, *absFS;
static u8 dTwist[2187], dFlip[2048], dSlice[495];
static int absKS = 0, absKF = 0, absKT = 0;
static u8 *absTFp; // nibble-packed absTF (values <= 15), half the footprint
static int tfDist(int twist, int flip, int slice){
  int p = (twist * 2048 + flip) * absKS + dSlice[slice];
  if(absTFp) return (absTFp[p >> 1] >> ((p & 1) << 2)) & 15;
  return absTF[p];
}
static int cfgUseAbs = 0;
static int cfgEnumAbsMask = 7; // abstraction tables built/applied: 1 absTF, 2 absTS, 4 absFS
static u8 *lvlBound[17], *ballE3[17], *ballE3u2[17], *fE, *pdbSU1, *pdbSU2;
// Joint ball bounds: ballTU[rem][twist*1320+u1] is the smallest edge phase-2 bound of
// any G1 endpoint reachable within rem moves in the (twist, edge-triple) projection.
// The joint constraint (twist must also reach zero) makes these dominate the single
// coordinate balls ballE3/ballE3u2 and the pdbSU total bounds. Measured on practice:
// the joint tables prune no node the single balls miss (the twist/flip/slice constraint
// is free at the remaining depths that matter) while halving the node rate, so they
// ship disabled; the build and lookup paths stay behind cfgUseJB.
static int cfgUseJB = 0;
// Exact phase-1 distance under the 16 UD-axis symmetries: pairDenseOf maps a
// (twist,flip) pair to its symmetry-class id, pairMaskOf lists the symmetries
// reaching the canonical pair, transPair/transMask give canonical child
// classes per move, and exactDist holds nibble distances per (class, slice).
static int cfgExact1 = 1;
static int cfgExactDepth = 8;
static u16 symTwist[16][2187], symFlip[16][2048], symSlice[16][495];
static u16 symFlipBase[16][2048]; // flip coord with edge orientations permuted only
static u16 flipDelta[16][495]; // slice-dependent flip correction for axis-swap symmetries
static u16 twistCanonVal[2187];
static u16 twistMask[2187];
static u16 twistDense[2187];
static int twistRep[2187];
static int nTwistClass = 0;
static u8 *exactDist;
static int exactNDense = 0;
static int exactLevelCount[17];
// Canonical orbit id: minimise the twist coordinate over the symmetries,
// then the (slice-corrected) flip coordinate, then the slice coordinate.
static int exactOrbitId(int twist, int flip, int slice){
  int mask = twistMask[twist];
  int fCanon = 9999;
  int mm = mask;
  while(mm){ int s = __builtin_ctz(mm); mm &= mm - 1; int fv = symFlipBase[s][flip] ^ flipDelta[s][slice]; if(fv < fCanon) fCanon = fv; }
  int slCanon = 999;
  mm = mask;
  while(mm){
    int s = __builtin_ctz(mm); mm &= mm - 1;
    if((symFlipBase[s][flip] ^ flipDelta[s][slice]) != fCanon) continue;
    int v = symSlice[s][slice];
    if(v < slCanon) slCanon = v;
  }
  return ((twistDense[twistCanonVal[twist]] * 2048) + fCanon) * 495 + slCanon;
}
static int exactDistOf(int twist, int flip, int slice){
  int id = exactOrbitId(twist, flip, slice);
  int v = (exactDist[id >> 1] >> ((id & 1) << 2)) & 15;
  return v == 15 ? cfgExactDepth + 1 : v;
}
static u8 *ballTU[17], *ballFU[17], *ballSU1[17], *ballSU2[17];
// Corner/edge joint total bounds: cuBound1[cp*1320+u1] = min over G1 endpoints E of
// (phase-1 distance in the (corner, edge-triple) projection + max(corner, edge) phase-2
// bound of E). Pruning with d+1+cuBound >= best cuts subtrees whose reachable endpoints
// all pair a bad corner permutation with a bad edge triple, which the single-coordinate
// balls cannot see.
static u8 *cuBound1, *cuBound2;
// Measured on i001: the corner/edge joint bounds prune 0.03% of the L14 tree (the
// projection forgets the slice-perm coupling that makes low phase-2 endpoints rare)
// while halving the node rate, so they ship disabled like the joint balls.
static int cfgUseCU = 0;
static u8 *tsMovePrun, *fsMovePrun;
static u32 *tsPack; static u16 *fsPack;
static u8 *ballBestFromC[17], *ballBestFromE[17], *ballBestFromE2[17];


static u8 *bfsPair(const u16 *TA, int A, const u16 *TB, int B, int sa, int sb, const u8 *moves, int nm, int maxD){
  int N = A * B;
  u8 *dist = alloc(N);
  for(int i = 0; i < N; i++) dist[i] = 255;
  unsigned char *mark = allocMark();
  u32 *q = alloc(N * 4);
  int head = 0, tail = 0;
  dist[sa * B + sb] = 0;
  q[tail++] = sa * B + sb;
  int d = 0;
  while(head < tail && d < maxD){
    int levelEnd = tail;
    d++;
    while(head < levelEnd){
      u32 s = q[head++];
      int a = s / B, b = s - a * B;
      const u16 *ta = &TA[a * 18]; const u16 *tb = &TB[b * 18];
      for(int j = 0; j < nm; j++){
        int m = moves[j];
        u32 t = ta[m] * B + tb[m];
        if(dist[t] == 255){ dist[t] = d; q[tail++] = t; }
      }
    }
  }
  if(d >= maxD) for(int s = 0; s < N; s++) if(dist[s] == 255) dist[s] = maxD + 1;
  allocReset(mark);
  return dist;
}
// Exact distance in the abstraction (A exact, B exact, C collapsed to its distance
// class): BFS from the goal over reverse edges. A predecessor class k of class k2
// under move m exists when some C state of class k moves into class k2.
static u8 *bfsAbs(const u16 *TA, int A, const u16 *TB, int B, const u16 *TC, int C, const u8 *dC, int *outK){
  int K = 0;
  for(int c = 0; c < C; c++) if(dC[c] + 1 > K) K = dC[c] + 1;
  *outK = K;
  // Reverse class transitions: rk[k2*18+m] is a bitmask of predecessor classes.
  static u32 rk[64 * 18];
  for(int i = 0; i < K * 18; i++) rk[i] = 0;
  for(int c = 0; c < C; c++){
    int k = dC[c];
    for(int m = 0; m < 18; m++) rk[dC[TC[c * 18 + m]] * 18 + m] |= 1u << k;
  }
  // Inverse move tables (moves are permutations of each coordinate).
  int N = A * B * K;
  u8 *dist = alloc(N);
  for(int i = 0; i < N; i++) dist[i] = 255;
  unsigned char *mark = allocMark();
  u16 *invA = alloc(A * 18 * 2), *invB = alloc(B * 18 * 2);
  for(int a = 0; a < A; a++) for(int m = 0; m < 18; m++) invA[TA[a * 18 + m] * 18 + m] = (u16)a;
  for(int b = 0; b < B; b++) for(int m = 0; m < 18; m++) invB[TB[b * 18 + m] * 18 + m] = (u16)b;
  u32 *q = alloc(N * 4);
  int head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  int d = 0;
  while(head < tail){
    int levelEnd = tail;
    d++;
    while(head < levelEnd){
      u32 s = q[head++];
      int k2 = s % K;
      int ab = s / K;
      int b2 = ab % B, a2 = ab / B;
      for(int m = 0; m < 18; m++){
        u32 mask = rk[k2 * 18 + m];
        if(!mask) continue;
        int a = invA[a2 * 18 + m], b = invB[b2 * 18 + m];
        int base = (a * B + b) * K;
        for(int k = 0; k < K; k++){
          if(!(mask & (1u << k))) continue;
          u32 t = base + k;
          if(dist[t] == 255){ dist[t] = d; q[tail++] = t; }
        }
      }
    }
  }
  allocReset(mark);
  return dist;
}
static u8 *bfsSingle(const u16 *T, int size, const u8 *moves, int nm){
  u8 *dist = alloc(size);
  for(int i = 0; i < size; i++) dist[i] = 255;
  unsigned char *mark = allocMark();
  u32 *q = alloc(size * 4);
  int head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  int d = 0;
  while(head < tail){
    int levelEnd = tail;
    d++;
    while(head < levelEnd){
      u32 s = q[head++];
      const u16 *ts = &T[s * 18];
      for(int j = 0; j < nm; j++){ u32 t = ts[moves[j]]; if(dist[t] == 255){ dist[t] = d; q[tail++] = t; } }
    }
  }
  allocReset(mark);
  return dist;
}
// Bucket relaxation: dist[s] = min over seeds e of (moves(s,e) + seed[e]) over the pair graph.
// Pair version of ballMinSingle: out[r][a*B+b] = min over paths of length <= r in the
// (A,B) projection of base at the path end.
static void ballMinPair(const u16 *TA, int A, const u16 *TB, int B, const u8 *base, int R, u8 **out){
  int N = A * B;
  u8 *g = alloc(N);
  memcpy(g, base, N);
  out[0] = g;
  for(int r = 1; r <= R; r++){
    u8 *gn = alloc(N);
    for(int a = 0; a < A; a++){
      const u16 *ta = &TA[a * 18];
      u8 *grow = &gn[a * B];
      for(int b = 0; b < B; b++){
        const u16 *tb = &TB[b * 18];
        int mn = g[a * B + b];
        for(int m = 0; m < 18; m++){ int v = g[ta[m] * B + tb[m]]; if(v < mn) mn = v; }
        grow[b] = (u8)mn;
      }
    }
    out[r] = gn;
    g = gn;
  }
}
static void relaxPair(u8 *dist, const u16 *TA, int A, const u16 *TB, int B){
  int N = A * B;
  unsigned char *mark = allocMark();
  int maxB = 64;
  u32 **buckets = alloc(maxB * sizeof(u32*));
  int *bn = alloc(maxB * 4), *bcap = alloc(maxB * 4);
  for(int i = 0; i < maxB; i++){ buckets[i] = 0; bn[i] = 0; bcap[i] = 0; }
  for(int s = 0; s < N; s++){
    int d = dist[s];
    if(d != 255){
      if(bn[d] == bcap[d]){ bcap[d] = bcap[d] ? bcap[d] * 2 : 1024; u32 *nb = alloc(bcap[d] * 4); if(buckets[d]) memcpy(nb, buckets[d], bn[d] * 4); buckets[d] = nb; }
      buckets[d][bn[d]++] = s;
    }
  }
  for(int d = 0; d < maxB; d++){
    for(int bi = 0; bi < bn[d]; bi++){
      u32 s = buckets[d][bi];
      if(dist[s] != d) continue;
      int a = s / B, b = s - a * B;
      const u16 *ta = &TA[a * 18]; const u16 *tb = &TB[b * 18];
      for(int m = 0; m < 18; m++){
        u32 t = ta[m] * B + tb[m];
        if(dist[t] > d + 1){
          dist[t] = d + 1;
          if(d + 1 < maxB){
            if(bn[d+1] == bcap[d+1]){ bcap[d+1] = bcap[d+1] ? bcap[d+1] * 2 : 1024; u32 *nb = alloc(bcap[d+1] * 4); if(buckets[d+1]) memcpy(nb, buckets[d+1], bn[d+1] * 4); buckets[d+1] = nb; }
            buckets[d+1][bn[d+1]++] = t;
          }
        }
      }
    }
  }
  allocReset(mark);
}
static void ballMinSingle(const u16 *T, int size, const u8 *base, int R, u8 **out){
  u8 *g = alloc(size);
  memcpy(g, base, size);
  out[0] = g;
  for(int r = 1; r <= R; r++){
    u8 *gn = alloc(size);
    int mx = 0;
    for(int s = 0; s < size; s++){
      int mn = g[s];
      const u16 *ts = &T[s * 18];
      for(int m = 0; m < 18; m++){ int v = g[ts[m]]; if(v < mn) mn = v; }
      gn[s] = mn;
      if(mn > mx) mx = mn;
    }
    out[r] = gn;
    g = gn;
    if(mx == 0){ for(int k = r + 1; k <= R; k++) out[k] = gn; break; }
  }
}

static int cfgEnumRow;
static int cfgEnumPack;
static void buildExact1(void);
static void buildPruning(void){
  static const u8 ALL18[18] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17};
  twistSlice = bfsPair(twistMove, 2187, sliceMove, 495, 0, 0, ALL18, 18, 99);
  flipSlice = bfsPair(flipMove, 2048, sliceMove, 495, 0, 0, ALL18, 18, 99);
  flipTwist = bfsPair(twistMove, 2187, flipMove, 2048, 0, 0, ALL18, 18, 99);
  if(cfgUseAbs){
    u8 *dt = bfsSingle(twistMove, 2187, ALL18, 18);
    u8 *df = bfsSingle(flipMove, 2048, ALL18, 18);
    u8 *ds = bfsSingle(sliceMove, 495, ALL18, 18);
    for(int i = 0; i < 2187; i++) dTwist[i] = dt[i];
    for(int i = 0; i < 2048; i++) dFlip[i] = df[i];
    for(int i = 0; i < 495; i++) dSlice[i] = ds[i];
    if(cfgEnumAbsMask & 1){
      absTF = bfsAbs(twistMove, 2187, flipMove, 2048, sliceMove, 495, dSlice, &absKS);
      int nTF = 2187 * 2048 * absKS;
      absTFp = alloc((nTF + 1) / 2);
      for(int i = 0; i < nTF; i++){
        int v = absTF[i] > 15 ? 15 : absTF[i];
        if(i & 1) absTFp[i >> 1] |= (u8)(v << 4);
        else absTFp[i >> 1] = (u8)v;
      }
    }
    if(cfgEnumAbsMask & 2) absTS = bfsAbs(twistMove, 2187, sliceMove, 495, flipMove, 2048, dFlip, &absKF);
    if(cfgEnumAbsMask & 4) absFS = bfsAbs(flipMove, 2048, sliceMove, 495, twistMove, 2187, dTwist, &absKT);
  }
  cornerDistAll = bfsSingle(cornerMove, 40320, ALL18, 18);
  cornerSlice = bfsPair(cornerMove, 40320, slicePermMove, 24, 0, 0, MOVES2, 10, 99);
  edgeSlice = bfsPair(edgeMove, 40320, slicePermMove, 24, 0, 0, MOVES2, 10, 99);
  u8 *cornerSliceMin = alloc(40320);
  for(int cp = 0; cp < 40320; cp++){
    int mn = 255;
    for(int sp = 0; sp < 24; sp++){ int v = cornerSlice[cp * 24 + sp]; if(v < mn) mn = v; }
    cornerSliceMin[cp] = mn;
  }
  u8 *ballC[17];
  ballMinSingle(cornerMove, 40320, cornerSliceMin, 16, ballC);
  for(int rem = 0; rem <= 16; rem++){
    lvlBound[rem] = alloc(40320);
    for(int cp = 0; cp < 40320; cp++){
      int bc = ballC[rem][cp];
      int cd = cornerDistAll[cp] - rem;
      lvlBound[rem][cp] = bc > cd ? bc : (cd > 0 ? cd : 0);
    }
  }
  for(int k = 16; k >= 0; k--){
    ballBestFromC[k] = alloc(40320);
    for(int cp = 0; cp < 40320; cp++){
      int v = k + ballC[k][cp];
      if(k < 16 && ballBestFromC[k + 1][cp] < v) v = ballBestFromC[k + 1][cp];
      ballBestFromC[k][cp] = v > 250 ? 250 : v;
    }
  }
  u8 *dist2e6 = bfsPair(urtoulMove, 1320, ubtodfMove, 1320, 0, 114, MOVES2, 10, 99);
  u8 *edge3Min = alloc(1320), *edge3Min2 = alloc(1320);
  for(int u1 = 0; u1 < 1320; u1++){ int mn = 255; for(int u2 = 0; u2 < 1320; u2++){ int v = dist2e6[u1 * 1320 + u2]; if(v < mn) mn = v; } edge3Min[u1] = mn; }
  for(int u2 = 0; u2 < 1320; u2++){ int mn = 255; for(int u1 = 0; u1 < 1320; u1++){ int v = dist2e6[u1 * 1320 + u2]; if(v < mn) mn = v; } edge3Min2[u2] = mn; }
  ballMinSingle(urtoulMove, 1320, edge3Min, 16, ballE3);
  ballMinSingle(ubtodfMove, 1320, edge3Min2, 16, ballE3u2);
  for(int k = 16; k >= 0; k--){
    ballBestFromE[k] = alloc(1320);
    ballBestFromE2[k] = alloc(1320);
    for(int u = 0; u < 1320; u++){
      int v = k + ballE3[k][u];
      if(k < 16 && ballBestFromE[k + 1][u] < v) v = ballBestFromE[k + 1][u];
      ballBestFromE[k][u] = v > 250 ? 250 : v;
      int v2 = k + ballE3u2[k][u];
      if(k < 16 && ballBestFromE2[k + 1][u] < v2) v2 = ballBestFromE2[k + 1][u];
      ballBestFromE2[k][u] = v2 > 250 ? 250 : v2;
    }
  }
  {
    u8 epS[12];
    u8 u1G1[1320], u2G1[1320];
    for(int v = 0; v < 1320; v++){
      edge3Set(epS, 0, v);
      u1G1[v] = 1;
      for(int i = 8; i < 12; i++) if(epS[i] <= 2) u1G1[v] = 0;
      edge3Set(epS, 3, v);
      u2G1[v] = 1;
      for(int i = 8; i < 12; i++) if(epS[i] >= 3 && epS[i] <= 5) u2G1[v] = 0;
    }
    fE = alloc(1320 * 1320);
    for(int i = 0; i < 1320 * 1320; i++) fE[i] = 255;
    for(int u1 = 0; u1 < 1320; u1++) if(u1G1[u1]) for(int u2 = 0; u2 < 1320; u2++) if(u2G1[u2]) fE[u1 * 1320 + u2] = dist2e6[u1 * 1320 + u2];
    relaxPair(fE, urtoulMove, 1320, ubtodfMove, 1320);
    if(cfgUseCU){
      cuBound1 = alloc(40320 * 1320);
      cuBound2 = alloc(40320 * 1320);
      for(int cp = 0; cp < 40320; cp++){
        int cm = cornerSliceMin[cp];
        for(int u = 0; u < 1320; u++){
          cuBound1[cp * 1320 + u] = u1G1[u] ? (cm > edge3Min[u] ? cm : edge3Min[u]) : 255;
          cuBound2[cp * 1320 + u] = u2G1[u] ? (cm > edge3Min2[u] ? cm : edge3Min2[u]) : 255;
        }
      }
      relaxPair(cuBound1, cornerMove, 40320, urtoulMove, 1320);
      relaxPair(cuBound2, cornerMove, 40320, ubtodfMove, 1320);
    }
  }
  {
    // pdbSU: min over G1 endpoints of (slice/u moves to endpoint + its edge phase-2 distance).
    pdbSU1 = alloc(495 * 1320);
    pdbSU2 = alloc(495 * 1320);
    for(int i = 0; i < 495 * 1320; i++){ pdbSU1[i] = 255; pdbSU2[i] = 255; }
    for(int u = 0; u < 1320; u++){ pdbSU1[u] = edge3Min[u]; pdbSU2[u] = edge3Min2[u]; }
    relaxPair(pdbSU1, sliceMove, 495, urtoulMove, 1320);
    relaxPair(pdbSU2, sliceMove, 495, ubtodfMove, 1320);
  }
  if(cfgUseJB){
    u8 *baseTU = alloc(2187 * 1320);
    for(int t = 0; t < 2187; t++) for(int u = 0; u < 1320; u++) baseTU[t * 1320 + u] = t == 0 ? edge3Min[u] : 255;
    ballMinPair(twistMove, 2187, urtoulMove, 1320, baseTU, 16, ballTU);
    u8 *baseFU = alloc(2048 * 1320);
    for(int f = 0; f < 2048; f++) for(int u = 0; u < 1320; u++) baseFU[f * 1320 + u] = f == 0 ? edge3Min2[u] : 255;
    ballMinPair(flipMove, 2048, ubtodfMove, 1320, baseFU, 16, ballFU);
    u8 *baseSU1 = alloc(495 * 1320);
    for(int s = 0; s < 495; s++) for(int u = 0; u < 1320; u++) baseSU1[s * 1320 + u] = s == 0 ? edge3Min[u] : 255;
    ballMinPair(sliceMove, 495, urtoulMove, 1320, baseSU1, 16, ballSU1);
    u8 *baseSU2 = alloc(495 * 1320);
    for(int s = 0; s < 495; s++) for(int u = 0; u < 1320; u++) baseSU2[s * 1320 + u] = s == 0 ? edge3Min2[u] : 255;
    ballMinPair(sliceMove, 495, ubtodfMove, 1320, baseSU2, 16, ballSU2);
  }
  if(cfgExact1) buildExact1();
  // Combined per-node-row tables: for a fixed node, the 18 move entries sit in one cache line.
  if(cfgEnumRow){
  tsMovePrun = alloc(2187 * 495 * 18);
  for(int t = 0; t < 2187; t++) for(int sl = 0; sl < 495; sl++){
    int base = (t * 495 + sl) * 18;
    for(int m = 0; m < 18; m++) tsMovePrun[base + m] = twistSlice[twistMove[t * 18 + m] * 495 + sliceMove[sl * 18 + m]];
  }
  fsMovePrun = alloc(2048 * 495 * 18);
  for(int f = 0; f < 2048; f++) for(int sl = 0; sl < 495; sl++){
    int base = (f * 495 + sl) * 18;
    for(int m = 0; m < 18; m++) fsMovePrun[base + m] = flipSlice[flipMove[f * 18 + m] * 495 + sliceMove[sl * 18 + m]];
  }
  }
  // Packed child rows: one load per move yields child coordinates and the pair bound.
  if(cfgEnumPack){
  tsPack = alloc(2187 * 495 * 18 * 4);
  for(int t = 0; t < 2187; t++) for(int sl = 0; sl < 495; sl++){
    int base = (t * 495 + sl) * 18;
    for(int m = 0; m < 18; m++){
      int ct = twistMove[t * 18 + m], cs = sliceMove[sl * 18 + m];
      tsPack[base + m] = (u32)ct | ((u32)cs << 12) | ((u32)twistSlice[ct * 495 + cs] << 21);
    }
  }
  fsPack = alloc(2048 * 495 * 18 * 2);
  for(int f = 0; f < 2048; f++) for(int sl = 0; sl < 495; sl++){
    int base = (f * 495 + sl) * 18;
    for(int m = 0; m < 18; m++){
      int cf = flipMove[f * 18 + m], cs = sliceMove[sl * 18 + m];
      fsPack[base + m] = (u16)(cf | (flipSlice[cf * 495 + cs] << 11));
    }
  }
  }
}

// ---- pattern databases (4-bit packed) ----
// BFS frontier: one bitset per last-move face (7 incl. "none"); expanding a state skips moves of
// its discovery face, which is sound because same-face continuations are reachable one level up.
// Distances are built in a byte array, then packed to 4 bits.
static u8 *cornerPDB; // 40320*2187 states, packed
static u8 *edgePDB;   // 665280*64 states, packed (subset A goal = coord 0)
static u8 *edgePDBB;  // same abstract graph, distances to subset B's goal coordinate
static inline int pdbGet(const u8 *pdb, u32 idx){
  u8 b = pdb[idx >> 1];
  return (idx & 1) ? (b >> 4) : (b & 15);
}
static u8 NEXTF[7][18], NEXTFN[7], FACEOF[18];
static void buildNextF(void){
  for(int m = 0; m < 18; m++) FACEOF[m] = m / 3;
  for(int f = 0; f < 7; f++){
    int n = 0;
    for(int m = 0; m < 18; m++) if(f == 6 || FACEOF[m] != f) NEXTF[f][n++] = m;
    NEXTFN[f] = n;
  }
}
static void packPDBInto(u8 *pdb, const u8 *dist, int N){
  for(int i = 0; i < N; i += 2){
    int lo = dist[i], hi = i + 1 < N ? dist[i + 1] : 15;
    pdb[i >> 1] = lo | (hi << 4);
  }
}

// Corner PDB BFS: frontier grouped by corner permutation (counting sort between levels),
// packed 4-bit distance check, parent-face move exclusion via per-face unrolled expansion.
#define CEXPAND(M) { u32 t = cb[M] + tm[M]; u8 pb = pdb[t >> 1]; int nib = (t & 1) ? (pb >> 4) : (pb & 15); if(nib == 15){ pdb[t >> 1] = (t & 1) ? ((pb & 15) | (d << 4)) : ((pb & 240) | d); nxtArr[nn++] = (cbcp[M] << 15) | (tm[M] << 3) | (M / 3); } }
static void buildCornerPDB(void){
  buildNextF();
  int N = 40320 * 2187;
  cornerPDB = alloc((N + 1) / 2);
  u8 *pdb = cornerPDB;
  for(int i = 0; i < (N + 1) / 2; i++) pdb[i] = 255;
  unsigned char *mark = allocMark();
  u32 *cpBase = alloc(40320 * 18 * 4);
  u32 *tw32 = alloc(2187 * 18 * 4);
  for(int i = 0; i < 40320 * 18; i++) cpBase[i] = (u32)cornerMove[i] * 2187;
  for(int i = 0; i < 2187 * 18; i++) tw32[i] = twistMove[i];
  u32 *nxtArr = alloc(48000000 * 4);
  u16 *aux = alloc(48000000 * 2);
  int *counts = alloc(40320 * 4), *starts = alloc(40320 * 4), *cursors = alloc(40320 * 4);
  pdb[0] = 240; // state 0 -> distance 0, state 1 still 15
  aux[0] = 6; // tw=0, face=6
  for(int i = 0; i < 40320; i++){ starts[i] = 0; counts[i] = 0; }
  counts[0] = 1;
  int d = 0;
  for(;;){
    d++;
    int nn = 0;
    for(int cp = 0; cp < 40320; cp++){
      int cnt = counts[cp];
      if(!cnt) continue;
      const u32 *cb = &cpBase[cp * 18];
      u32 cbcp[18];
      for(int m = 0; m < 18; m++) cbcp[m] = cornerMove[cp * 18 + m];
      int end = starts[cp] + cnt;
      for(int i = starts[cp]; i < end; i++){
        u16 v = aux[i];
        const u32 *tm = &tw32[(v >> 3) * 18];
        switch(v & 7){
          case 0: CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(12) CEXPAND(13) CEXPAND(14) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
          case 1: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(12) CEXPAND(13) CEXPAND(14) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
          case 2: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(12) CEXPAND(13) CEXPAND(14) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
          case 3: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(12) CEXPAND(13) CEXPAND(14) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
          case 4: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
          case 5: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(12) CEXPAND(13) CEXPAND(14) break;
          default: CEXPAND(0) CEXPAND(1) CEXPAND(2) CEXPAND(3) CEXPAND(4) CEXPAND(5) CEXPAND(6) CEXPAND(7) CEXPAND(8) CEXPAND(9) CEXPAND(10) CEXPAND(11) CEXPAND(12) CEXPAND(13) CEXPAND(14) CEXPAND(15) CEXPAND(16) CEXPAND(17) break;
        }
      }
    }
    if(nn == 0) break;
    for(int i = 0; i < 40320; i++) counts[i] = 0;
    for(int i = 0; i < nn; i++) counts[nxtArr[i] >> 15]++;
    int off = 0;
    for(int i = 0; i < 40320; i++){ starts[i] = off; cursors[i] = off; off += counts[i]; }
    for(int i = 0; i < nn; i++){ u32 v = nxtArr[i]; aux[cursors[v >> 15]++] = v & 32767; }
  }
  allocReset(mark);
}

static void buildEdgeTrans(void){
  rankTrans = alloc(665280 * 18 * 4); deltaBits = alloc(665280 * 18);
  u8 invP[18][12];
  for(int m = 0; m < 18; m++) for(int i = 0; i < 12; i++) invP[m][moveEp[m][i]] = i;
  u8 pos[6], npos[6];
  for(int r = 0; r < 665280; r++){
    unrankPos6(r, pos);
    for(int m = 0; m < 18; m++){
      u8 db = 0;
      for(int j = 0; j < 6; j++){ npos[j] = invP[m][pos[j]]; if(moveDelta[m][npos[j]]) db |= 1 << j; }
      rankTrans[r * 18 + m] = rankPos6(npos);
      deltaBits[r * 18 + m] = db;
    }
  }
}
static void buildEdgePDBFrom(u8 *pdb, int startCoord){
  int N = 665280 * 64;
  unsigned char *mark = allocMark();
  u8 *dist = alloc(N);
  for(int i = 0; i < N; i++) dist[i] = 255;
  u64 *cur[7];
  for(int f = 0; f < 7; f++){ cur[f] = alloc(665280 * 8); for(int i = 0; i < 665280; i++) cur[f][i] = 0; }
  u32 *nxtArr = alloc(24000000 * 4);
  dist[startCoord] = 0;
  cur[6][startCoord >> 6] |= 1ull << (startCoord & 63);
  int d = 0;
  for(;;){
    d++;
    int nn = 0;
    for(int rank = 0; rank < 665280; rank++){
      u64 anyw = 0;
      for(int f = 0; f < 7; f++) anyw |= cur[f][rank];
      if(!anyw) continue;
      const u32 *rt = &rankTrans[rank * 18];
      const u8 *db = &deltaBits[rank * 18];
      u32 base[18];
      for(int m = 0; m < 18; m++) base[m] = rt[m] << 6;
      for(int f = 0; f < 7; f++){
        u64 word = cur[f][rank];
        if(!word) continue;
        const u8 *moves = NEXTF[f];
        int nm = NEXTFN[f];
        while(word){
          int ori = __builtin_ctzll(word); word &= word - 1;
          for(int j = 0; j < nm; j++){
            int m = moves[j];
            u32 t = base[m] | (ori ^ db[m]);
            if(dist[t] == 255){
              dist[t] = d;
              nxtArr[nn++] = (t << 3) | FACEOF[m];
            }
          }
        }
      }
    }
    if(nn == 0) break;
    for(int f = 0; f < 7; f++) for(int i = 0; i < 665280; i++) cur[f][i] = 0;
    for(int i = 0; i < nn; i++){ u32 v = nxtArr[i]; u32 t = v >> 3; cur[v & 7][t >> 6] |= 1ull << (t & 63); }
  }
  packPDBInto(pdb, dist, N);
  allocReset(mark);
}
static void buildEdgePDB(void){
  int N = 665280 * 64;
  edgePDB = alloc((N + 1) / 2);
  edgePDBB = alloc((N + 1) / 2);
  buildEdgeTrans(); // rankTrans/deltaBits persist for search; allocate outside the reset mark
  unsigned char *mark = allocMark();
  buildEdgePDBFrom(edgePDB, 0);
  u8 goalPos[6] = {6, 7, 8, 9, 10, 11};
  buildEdgePDBFrom(edgePDBB, rankPos6(goalPos) * 64);
  allocReset(mark);
}

// ---- phase-2 meet-in-the-middle: BFS from solved over phase-2 moves to depth MITM_D ----
// Stored lengths are exact phase-2 distances; a finish is accepted only when its first move's
// face differs from the DFS path's last face, keeping every junction merge-free.
// Packed sequence: len in bits 60..63, move i (value+1) in bits 5*i.
#define MITM_D 8
static u32 *mitmKeys; static u8 *mitmSp; static u64 *mitmVals;
static u32 mitmMask; static int mitmCount = 0;
static void mitmInsert(u32 keyCE, int sp, u64 val){
  u32 s = (keyCE * 2654435761u ^ (u32)(sp + 1) * 40503u) & mitmMask;
  for(;;){
    u32 k = mitmKeys[s];
    if(k == 4294967295u){ mitmKeys[s] = keyCE; mitmSp[s] = sp; mitmVals[s] = val; mitmCount++; return; }
    if(k == keyCE && mitmSp[s] == sp) return;
    s = (s + 1) & mitmMask;
  }
}
static int mitmHas(u32 keyCE, int sp){
  u32 s = (keyCE * 2654435761u ^ (u32)(sp + 1) * 40503u) & mitmMask;
  for(;;){
    u32 k = mitmKeys[s];
    if(k == keyCE && mitmSp[s] == sp) return 1;
    if(k == 4294967295u) return 0;
    s = (s + 1) & mitmMask;
  }
}
static void buildMitm(void){
  int CAP = 1 << 23;
  mitmMask = CAP - 1;
  mitmKeys = alloc(CAP * 4); mitmSp = alloc(CAP); mitmVals = alloc(CAP * 8);
  for(int i = 0; i < CAP; i++) mitmKeys[i] = 4294967295u;
  unsigned char *mark = allocMark();
  u32 *qK = alloc(CAP * 4); u8 *qS = alloc(CAP); u64 *qV = alloc(CAP * 8);
  int qh = 0, qt = 0;
  mitmInsert(0, 0, 0);
  qK[qt] = 0; qS[qt] = 0; qV[qt] = 0; qt++;
  while(qh < qt){
    u32 key = qK[qh]; int sp = qS[qh]; u64 val = qV[qh]; qh++;
    int d = (int)(val >> 60);
    if(d >= MITM_D) continue;
    int cp = key / 40320, ep = key - cp * 40320;
    u64 base = val & ((1ull << 60) - 1);
    const u16 *cm = &cornerMove[cp * 18], *em = &edgeMove[ep * 18], *sm = &slicePermMove[sp * 18];
    for(int j = 0; j < 10; j++){
      int m = MOVES2[j];
      int cp2 = cm[m], ep2 = em[m], sp2 = sm[m];
      u32 key2 = (u32)cp2 * 40320 + ep2;
      if(mitmHas(key2, sp2)) continue;
      u64 val2 = ((u64)(d + 1) << 60) | ((u64)(INV_MOVE[m] + 1)) | (base << 5);
      mitmInsert(key2, sp2, val2);
      qK[qt] = key2; qS[qt] = sp2; qV[qt] = val2; qt++;
    }
  }
  allocReset(mark);
}
static i64 mitmLookup(int cp, int ep, int sp){
  u32 keyCE = (u32)cp * 40320 + ep;
  u32 s = (keyCE * 2654435761u ^ (u32)(sp + 1) * 40503u) & mitmMask;
  for(;;){
    u32 k = mitmKeys[s];
    if(k == keyCE && mitmSp[s] == sp) return (i64)mitmVals[s];
    if(k == 4294967295u) return -1;
    s = (s + 1) & mitmMask;
  }
}
static u8 mitmSeq[16];
static int mitmDecode(u64 packed){
  int n = (int)(packed >> 60);
  for(int i = 0; i < n; i++) mitmSeq[i] = (u8)(((packed >> (5 * i)) & 31) - 1);
  return n;
}


// ---- search ----
// Sampling search: phase-1 nodes are naked (twist/flip/slice/corner coordinates only, no
// edge permutation tracked per node). A pass dives each phase-1 length L1 in ascending order
// under a per-level node cap; a level whose cap runs out is abandoned for this pass and the
// next pass re-dives it with a new deterministic noise seed and the tighter incumbent, so the
// budget buys good endpoints instead of proofs. Child order scores dist1*8 + corner ball
// bound + seeded hash noise. Endpoints rebuild the edge permutation from the move path, are
// memoised across passes, and are finished exactly by phase-2 IDA* with the MITM table.
// Budgets count nodes, never the clock, so runs are deterministic.
static u8 inBuf[54];
static u8 outBuf[64];
static u64 nodeClock = 0, sliceEnd = 0;
static int sliceAbort = 0;
static int bestLenRun = 99;
// Premove prefix of the search currently recording solutions. Ordinary searches carry a
// zero-length prefix; premove searches carry the prefix applied to their root cube. The
// effective best for the premoved cube allows one extra move because the prefix seam can
// merge away a move, so a solution equal to bestLenRun - prefixLen can still improve.
static const u8 *recPrefix = 0;
static int recPrefixLen = 0;
static int effBest(void){ return bestLenRun - recPrefixLen + (recPrefixLen > 0 ? 1 : 0); }
static int p2Subcap = 40000;
static u64 statP1 = 0, statP2 = 0, statEpSeen = 0, statP2Calls = 0;
static u64 statScanCalls = 0, statScanEvals = 0, statGpScans = 0, statGpEvals = 0, statScanVisits = 0;
static u64 statMitmLook = 0, statMitmHit = 0, statPasses = 0;
static int p2sub = 0, p2Abort = 0;
static u8 path1[24], path2[48], p2Tail[32];
static int p2TailLen = 0;

// Tunables (setCfg indices): 0 levelCap, 1 noiseAmp (0/3/7/15/31/63), 2 order
// (0 fixed, 1 insertion-sorted, 2 counting-sorted), 3 p2Order (0 fixed, 1 sorted),
// 4 pruneMode (0 combined move rows, 1 direct pair lookups), 5 useFlipTwist
// (0 off, 1 per child, 2 per node entry), 6 useLvlBound, 7 p2Subcap, 8 mitmDepth,
// 9 endpointOff (profiling), 10 useEdgeBall, 11 useFE (fE/pdbSU entry bounds),
// 12 scoreMode (0 dist1-primary, 1 ball-primary, 2 estimated-total-primary),
// 13 usePDB (0 off, 1 corner, 2 corner+edge; built at init when set),
// 14 totalMode (0 per-level sampling, 1 variable-length total DFS sampling),
// 15 lookahead (0 off, 1 endpoint lb2 filter/order, 2 + penultimate prune, 3 + penultimate order,
// 4 + grandparent prune, 5 + grandparent order),
// 16 pmMax (longest premove prefix, 3 or 4), 17 pmQuickCap (node cap per premove quick-solve),
// 18 pmDeepN (premove deep searches kept per orientation),
// 19 useJB (joint ball bounds bitmask: 1 twist/flip pairs, 2 slice pairs).
static int cfgLevelCap = 100000000;
static int cfgNoiseAmp = 15;
static int cfgOrder = 1;
static int cfgP2Order = 1;
static int cfgPruneMode = 1;
static int cfgUseFT = 2;
static int cfgUseLvl = 1;
static int cfgP2Subcap = 40000;
static int cfgMitmDepth = 8;
static int cfgEndpointOff = 0;
// Stage 6b tuning (practice A/B at 280M nodes): the FE prune and the edge-ball terms
// of the child bound never bind beyond the dist1 prune plus endpoint lookahead, so
// they ship off; ordering children by bound first (score mode 1) keeps the same
// trajectory at a higher node rate (4.04M vs 3.73M phase-1 nodes/s locally).
static int cfgUseEdge = 0;
static int cfgUseFE = 0;
static int cfgScoreMode = 1;
static int cfgUsePDB = 0;
static int cfgTotal = 0;
static int cfgLookahead = 2;
static int cfgPmMax = 4;
static int cfgPmQuickCap = 6000;
static int cfgPmDeepN = 20;
// Stage-8 lean enumeration tunables (setCfg 22..24): penultimate endpoint scan,
// child ordering by bound, joint (cp,u) ball bound inside the enumerator.
static int cfgEnumPenult = 1;
static int cfgEnumOrder = 1;
static int cfgEnumCU = 0;
static int cfgEnumFT = 0; // 1: flipTwist in child bound; 0: flipTwist at node entry
static int cfgEnumNoise = 15; // seeded noise amplitude added to child scores (0/7/15/31)
static int cfgEnumPenultOrder = 1; // 1: order penultimate children by minLb2; 0: prune only (baseline style)
static int cfgEnumAbs = 0; // strengthen child dist1 with abstraction tables (needs cfgUseAbs tables)
static int cfgEnumPack = 0; // packed child rows (tsPack/fsPack) instead of separate lookups
static int cfgEnumRow = 1; // per-node prune rows (tsMovePrun/fsMovePrun) for child bounds
static int cfgEnumAbsRem = 0; // apply abstraction bound only when rem1 >= this (0 = always)
static int cfgEnumAbsEntry = 0;
static int cfgEnumExact = 2;
static int cfgEnumExactDepth = 4;
static int cfgScanBudget = 100000;
static int cfgExactSkip = 0;
static int cfgScanGate = 99;
static int cfgScanExit = 1;
static int bcBuf[512];


static int dist1GtPair(int twist, int flip, int slice, int thr){
  // Pair-bound-only variant for endpoint scans: a child whose exact distance
  // exceeds thr has no endpoint thr moves below, and the scan's coordinate
  // checks reject those paths anyway, so the scan result is unchanged while
  // the per-node exact lookup disappears.
  int b = twistSlice[twist * 495 + slice];
  if(b > thr) return 1;
  int b2 = flipSlice[flip * 495 + slice]; if(b2 > b) b = b2;
  if(b > thr) return 1;
  int b3 = flipTwist[twist * 2048 + flip]; if(b3 > b) b = b3;
  return b > thr;
}
static int dist1GtPair2(int twist, int flip, int slice, int thr){
  int b = twistSlice[twist * 495 + slice];
  if(b > thr) return 1;
  return flipSlice[flip * 495 + slice] > thr;
}
static int dist1Gt(int twist, int flip, int slice, int thr){
  int b = twistSlice[twist * 495 + slice];
  if(b > thr) return 1;
  int b2 = flipSlice[flip * 495 + slice]; if(b2 > b) b = b2;
  if(b > thr) return 1;
  if(exactDist) return exactDistOf(twist, flip, slice) > thr;
  int b3 = flipTwist[twist * 2048 + flip]; if(b3 > b) b = b3;
  return b > thr;
}
static int dist1Of(int twist, int flip, int slice){
  if(exactDist) return exactDistOf(twist, flip, slice);
  int b = twistSlice[twist * 495 + slice];
  int b2 = flipSlice[flip * 495 + slice]; if(b2 > b) b = b2;
  int b3 = flipTwist[twist * 2048 + flip]; if(b3 > b) b = b3;
  if(cfgUseAbs){
    if(absTF){ int a1 = tfDist(twist, flip, slice); if(a1 > b) b = a1; }
    if(absTS){ int a2 = absTS[(twist * 495 + slice) * absKF + dFlip[flip]]; if(a2 > b) b = a2; }
    if(absFS){ int a3 = absFS[(flip * 495 + slice) * absKT + dTwist[twist]]; if(a3 > b) b = a3; }
  }
  return b;
}

// ---- UD-axis symmetries and the exact phase-1 distance table ----
// The 16 signed permutation matrices that map the UD axis to itself act on
// cubie states by conjugation. Their action on the (twist, flip, slice)
// coordinates gives symTwist/symFlip/symSlice; canonicalising (twist, flip)
// under them collapses the 2.2B phase-1 states to about 140M orbits whose
// exact distances a level BFS fills once at startup.
static const int CXYZ[8][3] = {{1,1,1},{-1,1,1},{-1,1,-1},{1,1,-1},{1,-1,1},{-1,-1,1},{-1,-1,-1},{1,-1,-1}};
static const int EXYZ[12][3] = {{1,1,0},{0,1,1},{-1,1,0},{0,1,-1},{1,-1,0},{0,-1,1},{-1,-1,0},{0,-1,-1},{1,0,1},{-1,0,1},{-1,0,-1},{1,0,-1}};
static int symM[16][5]; // m00,m02,m11,m20,m22
static int symDet[16];
static int symBuilt = 0;
typedef struct { u8 cp[8], co[8], ep[12], eo[12]; } Cubie;
static void cubieMul(Cubie *dst, const Cubie *t, const Cubie *s){
  for(int i = 0; i < 8; i++){ dst->cp[i] = s->cp[t->cp[i]]; dst->co[i] = (s->co[t->cp[i]] + t->co[i]) % 3; }
  for(int i = 0; i < 12; i++){ dst->ep[i] = s->ep[t->ep[i]]; dst->eo[i] = (s->eo[t->ep[i]] + t->eo[i]) & 1; }
}
static void cubieInv(Cubie *dst, const Cubie *s){
  for(int i = 0; i < 8; i++){ dst->cp[s->cp[i]] = i; dst->co[s->cp[i]] = (3 - s->co[i]) % 3; }
  for(int i = 0; i < 12; i++){ dst->ep[s->ep[i]] = i; dst->eo[s->ep[i]] = s->eo[i]; }
}
static void cubieId(Cubie *s){
  for(int i = 0; i < 8; i++){ s->cp[i] = i; s->co[i] = 0; }
  for(int i = 0; i < 12; i++){ s->ep[i] = i; s->eo[i] = 0; }
}
static void applyMv(const int *M, const int *v, int *o){
  o[0] = M[0] * v[0] + M[1] * v[2];
  o[1] = M[2] * v[1];
  o[2] = M[3] * v[0] + M[4] * v[2];
}
static int cornerIdxOf(const int *v){
  for(int i = 0; i < 8; i++) if(CXYZ[i][0] == v[0] && CXYZ[i][1] == v[1] && CXYZ[i][2] == v[2]) return i;
  return -1;
}
static int edgeIdxOf(const int *v){
  for(int i = 0; i < 12; i++) if(EXYZ[i][0] == v[0] && EXYZ[i][1] == v[1] && EXYZ[i][2] == v[2]) return i;
  return -1;
}
static void buildSymTables(void){
  if(symBuilt) return;
  symBuilt = 1;
  int si = 0;
  for(int ys = 0; ys < 2; ys++) for(int swap = 0; swap < 2; swap++) for(int sx = 0; sx < 2; sx++) for(int sz = 0; sz < 2; sz++){
    int a = swap ? 0 : (sx ? -1 : 1), b = swap ? (sx ? -1 : 1) : 0;
    int c = swap ? (sz ? -1 : 1) : 0, d = swap ? 0 : (sz ? -1 : 1);
    symM[si][0] = a; symM[si][1] = b; symM[si][2] = ys ? -1 : 1; symM[si][3] = c; symM[si][4] = d;
    symDet[si] = symM[si][2] * (a * d - b * c);
    si++;
  }
  // Corner face normals in clockwise order from the UD face, viewed from outside.
  int fcw[8][3][3];
  for(int q = 0; q < 8; q++){
    int x = CXYZ[q][0], y = CXYZ[q][1], z = CXYZ[q][2];
    fcw[q][0][0] = 0; fcw[q][0][1] = y; fcw[q][0][2] = 0;
    int xnFirst = (y * x * z > 0);
    fcw[q][1][0] = xnFirst ? x : 0; fcw[q][1][1] = 0; fcw[q][1][2] = xnFirst ? 0 : z;
    fcw[q][2][0] = xnFirst ? 0 : x; fcw[q][2][1] = 0; fcw[q][2][2] = xnFirst ? z : 0;
  }
  for(si = 0; si < 16; si++){
    const int *M = symM[si];
    int Minv[5] = {M[0], M[3], M[2], M[1], M[4]};
    // Direct geometric relabeling: the cubie at position p moves to sigma(p),
    // its UD sticker direction maps by M, and its reference sticker is the one
    // whose color relabels to the image cubie's reference color. (Group
    // conjugation by a cubie state would not flip orientation digits under
    // reflections, so the transform is computed from sticker directions.)
    int sigC[8], sigE[12];
    for(int q = 0; q < 8; q++){ int o[3]; applyMv(M, CXYZ[q], o); sigC[q] = cornerIdxOf(o); }
    for(int q = 0; q < 12; q++){ int o[3]; applyMv(M, EXYZ[q], o); sigE[q] = edgeIdxOf(o); }
    int refN[12][3], othN[12][3];
    for(int q = 0; q < 12; q++){
      if(EXYZ[q][1] != 0){ refN[q][0] = 0; refN[q][1] = EXYZ[q][1]; refN[q][2] = 0; }
      else { refN[q][0] = 0; refN[q][1] = 0; refN[q][2] = EXYZ[q][2]; }
      if(EXYZ[q][0] != 0){ othN[q][0] = EXYZ[q][0]; othN[q][1] = 0; othN[q][2] = 0; }
      else { othN[q][0] = 0; othN[q][1] = 0; othN[q][2] = EXYZ[q][2]; }
    }
    for(int v = 0; v < 2187; v++){
      u8 co[8], co2[8];
      int sum = 0, vv = v;
      for(int i = 6; i >= 0; i--){ co[i] = vv % 3; vv /= 3; sum += co[i]; }
      co[7] = (3 - (sum % 3)) % 3;
      for(int p = 0; p < 8; p++){
        int dir[3];
        applyMv(M, fcw[p][co[p]], dir);
        int pp = sigC[p], dig = 0;
        for(int k = 0; k < 3; k++) if(fcw[pp][k][0] == dir[0] && fcw[pp][k][1] == dir[1] && fcw[pp][k][2] == dir[2]) dig = k;
        co2[pp] = dig;
      }
      symTwist[si][v] = twistGet(co2);
    }
    for(int v = 0; v < 2048; v++){
      u8 eo[12], eo2[12];
      int sum = 0;
      for(int i = 0; i < 11; i++){ eo[i] = (v >> (10 - i)) & 1; sum += eo[i]; }
      eo[11] = sum & 1;
      for(int p = 0; p < 12; p++){
        int pp = sigE[p];
        int nc[3];
        applyMv(Minv, refN[pp], nc);
        const int *refDir = eo[p] ? othN[p] : refN[p];
        const int *othDir = eo[p] ? refN[p] : othN[p];
        const int *dirC = (nc[0] == refN[p][0] && nc[1] == refN[p][1] && nc[2] == refN[p][2]) ? refDir : othDir;
        int dir[3];
        applyMv(M, dirC, dir);
        eo2[pp] = (dir[0] == refN[pp][0] && dir[1] == refN[pp][1] && dir[2] == refN[pp][2]) ? 0 : 1;
      }
      symFlip[si][v] = flipGet(eo2);
    }
    for(int v = 0; v < 495; v++){
      u8 ep[12], ep2[12];
      int r = 494 - v, pos[4];
      for(int k = 4; k >= 1; k--){ int x = k - 1; while(CNK[x + 1][k] <= r) x++; pos[k - 1] = x; r -= CNK[x][k]; }
      unsigned used = 0;
      for(int k = 0; k < 4; k++){ ep[pos[k]] = 8 + k; used |= 1u << pos[k]; }
      int c = 0;
      for(int i = 0; i < 12; i++) if(!(used & (1u << i))) ep[i] = c++;
      for(int p = 0; p < 12; p++) ep2[sigE[p]] = sigE[ep[p]];
      symSlice[si][v] = sliceGet(ep2);
    }
    // Flip transform split: permuted orientations plus a slice-dependent
    // correction. Under an axis-swap symmetry the image cubie's reference
    // sticker is the old RL sticker for slice cubies and the old UD sticker
    // for UD cubies, which flips the orientation bit exactly when the cubie
    // type and the position type disagree.
    for(int v = 0; v < 2048; v++){
      u8 eo[12], eo2[12];
      int sum = 0;
      for(int i = 0; i < 11; i++){ eo[i] = (v >> (10 - i)) & 1; sum += eo[i]; }
      eo[11] = sum & 1;
      for(int p = 0; p < 12; p++) eo2[sigE[p]] = eo[p];
      symFlipBase[si][v] = flipGet(eo2);
    }
    int swapM = (M[1] != 0 || M[3] != 0);
    for(int v = 0; v < 495; v++){
      u8 ep[12], eoD[12];
      int r = 494 - v, pos[4];
      for(int k = 4; k >= 1; k--){ int x = k - 1; while(CNK[x + 1][k] <= r) x++; pos[k - 1] = x; r -= CNK[x][k]; }
      unsigned used = 0;
      for(int k = 0; k < 4; k++){ ep[pos[k]] = 8 + k; used |= 1u << pos[k]; }
      int c = 0;
      for(int i = 0; i < 12; i++) if(!(used & (1u << i))) ep[i] = c++;
      for(int p = 0; p < 12; p++) eoD[sigE[p]] = swapM ? ((ep[p] >= 8) ^ (p >= 8)) : 0;
      flipDelta[si][v] = flipGet(eoD);
    }
  }
  nTwistClass = 0;
  for(int t = 0; t < 2187; t++){
    int best = 9999, mask = 0;
    for(int s = 0; s < 16; s++){
      int v = symTwist[s][t];
      if(v < best){ best = v; mask = 1 << s; }
      else if(v == best) mask |= 1 << s;
    }
    twistCanonVal[t] = (u16)best;
    twistMask[t] = (u16)mask;
  }
  for(int t = 0; t < 2187; t++) if(twistCanonVal[t] == t){ twistDense[t] = (u16)nTwistClass; twistRep[nTwistClass] = t; nTwistClass++; }
}
static void buildExact1(void){
  buildSymTables();
  exactNDense = nTwistClass;
  int N = nTwistClass * 2048 * 495;
  exactDist = alloc((N + 1) / 2);
  for(int i = 0; i < (N + 1) / 2; i++) exactDist[i] = 0xFF;
  exactDist[0] = 0xF0; // solved orbit at distance 0
  unsigned char *mark = allocMark();
  // Child twist class and achieving mask per (twist class, move).
  u16 *ttDense = alloc(nTwistClass * 18 * 2);
  u16 *ttMask = alloc(nTwistClass * 18 * 2);
  for(int tc = 0; tc < nTwistClass; tc++){
    int rt = twistRep[tc];
    for(int m = 0; m < 18; m++){
      int t2 = twistMove[rt * 18 + m];
      ttDense[tc * 18 + m] = twistDense[twistCanonVal[t2]];
      ttMask[tc * 18 + m] = twistMask[t2];
    }
  }
  int rows = nTwistClass * 2048;
  int words = rows * 8;
  u64 *front = alloc(words * 8);
  u64 *nextF = alloc(words * 8);
  for(int i = 0; i < words; i++){ front[i] = 0; nextF[i] = 0; }
  front[0] = 1;
  for(int level = 0; level <= cfgExactDepth; level++){
    int cnt = 0;
    int nv = level + 1;
    for(int tc = 0; tc < nTwistClass; tc++){
      const u16 *drow = ttDense + tc * 18;
      const u16 *mrow = ttMask + tc * 18;
      for(int f = 0; f < 2048; f++){
        int row = tc * 2048 + f;
        const u16 *fm = flipMove + f * 18;
        for(int wi = 0; wi < 8; wi++){
          u64 word = front[row * 8 + wi];
          while(word){
            int bit = __builtin_ctzll(word);
            word &= word - 1;
            int sl = wi * 64 + bit;
            if(sl >= 495) continue;
            cnt++;
            if(level == cfgExactDepth) continue;
            const u16 *sm = sliceMove + sl * 18;
            for(int m = 0; m < 18; m++){
              int f2 = fm[m];
              int sl2 = sm[m];
              int mask = mrow[m];
              int fCanon = 9999;
              int mm = mask;
              while(mm){ int s = __builtin_ctz(mm); mm &= mm - 1; int fv = symFlipBase[s][f2] ^ flipDelta[s][sl2]; if(fv < fCanon) fCanon = fv; }
              int slCanon = 999;
              mm = mask;
              while(mm){
                int s = __builtin_ctz(mm); mm &= mm - 1;
                if((symFlipBase[s][f2] ^ flipDelta[s][sl2]) != fCanon) continue;
                int v = symSlice[s][sl2];
                if(v < slCanon) slCanon = v;
              }
              int nid = ((drow[m] * 2048) + fCanon) * 495 + slCanon;
              int nb = exactDist[nid >> 1];
              int ncur = (nid & 1) ? (nb >> 4) : (nb & 15);
              if(ncur == 15){
                exactDist[nid >> 1] = (nid & 1) ? (u8)((nb & 15) | (nv << 4)) : (u8)((nb & 0xF0) | nv);
                nextF[(drow[m] * 2048 + fCanon) * 8 + (slCanon >> 6)] |= 1ULL << (slCanon & 63);
              }
            }
          }
        }
      }
    }
    exactLevelCount[level] = cnt;
    if(cnt == 0) break;
    u64 *swap = front; front = nextF; nextF = swap;
    for(int i = 0; i < words; i++) nextF[i] = 0;
  }
  allocReset(mark);
}
__attribute__((export_name("symCheck"))) int symCheck(int seed){
  buildSymTables();
  static const int FN[6][3] = {{0,1,0},{1,0,0},{0,0,1},{0,-1,0},{-1,0,0},{0,0,-1}};
  u32 rng = (u32)seed * 2654435761u + 12345u;
  Cubie faceSt[6], moveSt[18];
  for(int f = 0; f < 6; f++){
    for(int i = 0; i < 8; i++){ faceSt[f].cp[i] = BCP[f][i]; faceSt[f].co[i] = BCO[f][i]; }
    for(int i = 0; i < 12; i++){ faceSt[f].ep[i] = BEP[f][i]; faceSt[f].eo[i] = BEO[f][i]; }
  }
  for(int m = 0; m < 18; m++){
    cubieId(&moveSt[m]);
    Cubie tmp;
    for(int p = 0; p <= m % 3; p++){ cubieMul(&tmp, &faceSt[m / 3], &moveSt[m]); moveSt[m] = tmp; }
  }
  int fcw[8][3][3];
  for(int q = 0; q < 8; q++){
    int x = CXYZ[q][0], y = CXYZ[q][1], z = CXYZ[q][2];
    fcw[q][0][0] = 0; fcw[q][0][1] = y; fcw[q][0][2] = 0;
    int xnFirst = (y * x * z > 0);
    fcw[q][1][0] = xnFirst ? x : 0; fcw[q][1][1] = 0; fcw[q][1][2] = xnFirst ? 0 : z;
    fcw[q][2][0] = xnFirst ? 0 : x; fcw[q][2][1] = 0; fcw[q][2][2] = xnFirst ? z : 0;
  }
  int refN[12][3], othN[12][3];
  for(int q = 0; q < 12; q++){
    if(EXYZ[q][1] != 0){ refN[q][0] = 0; refN[q][1] = EXYZ[q][1]; refN[q][2] = 0; }
    else { refN[q][0] = 0; refN[q][1] = 0; refN[q][2] = EXYZ[q][2]; }
    if(EXYZ[q][0] != 0){ othN[q][0] = EXYZ[q][0]; othN[q][1] = 0; othN[q][2] = 0; }
    else { othN[q][0] = 0; othN[q][1] = 0; othN[q][2] = EXYZ[q][2]; }
  }
  for(int trial = 0; trial < 300; trial++){
    Cubie s, tmp;
    cubieId(&s);
    for(int i = 0; i < 25; i++){
      rng = rng * 1664525u + 1013904223u;
      cubieMul(&tmp, &moveSt[(rng >> 16) % 18], &s);
      s = tmp;
    }
    rng = rng * 1664525u + 1013904223u;
    int m = (rng >> 16) % 18;
    Cubie sm;
    cubieMul(&sm, &moveSt[m], &s);
    for(int si = 0; si < 16; si++){
      const int *M = symM[si];
      int Minv[5] = {M[0], M[3], M[2], M[1], M[4]};
      int sigC[8], sigE[12];
      for(int q = 0; q < 8; q++){ int o[3]; applyMv(M, CXYZ[q], o); sigC[q] = cornerIdxOf(o); }
      for(int q = 0; q < 12; q++){ int o[3]; applyMv(M, EXYZ[q], o); sigE[q] = edgeIdxOf(o); }
      Cubie lhs, rhs, t2;
      const Cubie *srcs[2] = {&sm, &s};
      Cubie *dsts[2] = {&lhs, &t2};
      for(int w = 0; w < 2; w++){
        const Cubie *src = srcs[w];
        Cubie *dst = dsts[w];
        for(int p = 0; p < 8; p++){
          int pp = sigC[p];
          dst->cp[pp] = sigC[src->cp[p]];
          int dir[3];
          applyMv(M, fcw[p][src->co[p]], dir);
          int dig = 0;
          for(int k = 0; k < 3; k++) if(fcw[pp][k][0] == dir[0] && fcw[pp][k][1] == dir[1] && fcw[pp][k][2] == dir[2]) dig = k;
          dst->co[pp] = dig;
        }
        for(int p = 0; p < 12; p++){
          int pp = sigE[p];
          int h = src->ep[p];
          int hp = sigE[h];
          dst->ep[pp] = hp;
          int nc[3];
          applyMv(Minv, refN[hp], nc);
          const int *refDir = src->eo[p] ? othN[p] : refN[p];
          const int *othDir = src->eo[p] ? refN[p] : othN[p];
          const int *dirC = (nc[0] == refN[h][0] && nc[1] == refN[h][1] && nc[2] == refN[h][2]) ? refDir : othDir;
          int dir[3];
          applyMv(M, dirC, dir);
          dst->eo[pp] = (dir[0] == refN[pp][0] && dir[1] == refN[pp][1] && dir[2] == refN[pp][2]) ? 0 : 1;
        }
      }
      int n3[3];
      applyMv(symM[si], FN[m / 3], n3);
      int f2 = -1;
      for(int f = 0; f < 6; f++) if(FN[f][0] == n3[0] && FN[f][1] == n3[1] && FN[f][2] == n3[2]) f2 = f;
      int p = m % 3 + 1;
      int p2 = symDet[si] > 0 ? p : 4 - p;
      cubieMul(&rhs, &moveSt[f2 * 3 + (p2 - 1)], &t2);
      for(int i = 0; i < 8; i++) if(lhs.cp[i] != rhs.cp[i] || lhs.co[i] != rhs.co[i]) return 1000 + si;
      for(int i = 0; i < 12; i++) if(lhs.ep[i] != rhs.ep[i] || lhs.eo[i] != rhs.eo[i]) return 2000 + si;
    }
  }
  return 0;
}
static int dbgT, dbgF, dbgSl, dbgM, dbgD, dbgDc;
__attribute__((export_name("exactDbg"))) int exactDbg(int what){
  if(what == 0) return dbgT;
  if(what == 1) return dbgF;
  if(what == 2) return dbgSl;
  if(what == 3) return dbgM;
  if(what == 4) return dbgD;
  if(what == 5) return dbgDc;
  if(what == 6) return exactOrbitId(dbgT, dbgF, dbgSl);
  if(what == 7){
    int s = dbgM;
    return exactOrbitId(symTwist[s][dbgT], symFlipBase[s][dbgF] ^ flipDelta[s][dbgSl], symSlice[s][dbgSl]);
  }
  if(what == 8) return twistCanonVal[dbgT];
  if(what == 9) return twistMask[dbgT];
  if(what == 10) return symTwist[dbgM][dbgT];
  if(what == 11) return twistMask[symTwist[dbgM][dbgT]];
  if(what == 12) return symFlipBase[7][dbgF] ^ flipDelta[7][dbgSl];
  if(what == 13){
    int f2 = symFlipBase[dbgM][dbgF] ^ flipDelta[dbgM][dbgSl];
    int sl2 = symSlice[dbgM][dbgSl];
    return symFlipBase[6][f2] ^ flipDelta[6][sl2];
  }
  if(what == 14) return symFlipBase[7][dbgF];
  if(what == 15) return flipDelta[7][dbgSl];
  if(what == 16){
    int f2 = symFlipBase[dbgM][dbgF] ^ flipDelta[dbgM][dbgSl];
    return symFlipBase[6][f2];
  }
  if(what == 17) return flipDelta[6][symSlice[dbgM][dbgSl]];
  if(what == 18) return symSlice[dbgM][dbgSl];
  if(what == 19) return symFlipBase[dbgM][dbgF];
  return -1;
}
__attribute__((export_name("exactCheck"))) int exactCheck(int seed){
  if(!exactDist) return -1;
  u32 rng = (u32)seed * 2654435761u + 999u;
  for(int trial = 0; trial < 20000; trial++){
    rng = rng * 1664525u + 1013904223u;
    int t = (rng >> 8) % 2187;
    rng = rng * 1664525u + 1013904223u;
    int f = (rng >> 8) % 2048;
    rng = rng * 1664525u + 1013904223u;
    int sl = (rng >> 8) % 495;
    int d = exactDistOf(t, f, sl);
    for(int s = 0; s < 16; s++){
      int t2 = symTwist[s][t], f2 = symFlipBase[s][f] ^ flipDelta[s][sl], sl2 = symSlice[s][sl];
      if(exactDistOf(t2, f2, sl2) != d){ dbgT = t; dbgF = f; dbgSl = sl; dbgM = s; dbgD = d; dbgDc = exactDistOf(t2, f2, sl2); return 3000 + s; }
    }
    int hasStep = (d == 0);
    for(int m = 0; m < 18; m++){
      int dc = exactDistOf(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[sl * 18 + m]);
      if(dc < d - 1){ dbgT = t; dbgF = f; dbgSl = sl; dbgM = m; dbgD = d; dbgDc = dc; return 4000 + m; }
      if(dc == d - 1) hasStep = 1;
    }
    if(!hasStep) return 5000;
  }
  return 0;
}
__attribute__((export_name("exactStat"))) int exactStat(int what){
  if(what == 0) return exactNDense;
  if(what >= 1 && what <= 17) return exactLevelCount[what - 1];
  return -1;
}

typedef struct {
  int cap, mask, count, ready;
  u32 *kA; u16 *kB;
  short *proven, *exact, *aborted, *queued;
  u64 *pack0, *pack1;
} Memo;
static void memoInit(Memo *m){
  m->ready = 1;
  m->cap = 16384; m->mask = m->cap - 1; m->count = 0;
  m->kA = alloc(m->cap * 4); m->kB = alloc(m->cap * 2);
  m->proven = alloc(m->cap * 2); m->exact = alloc(m->cap * 2); m->aborted = alloc(m->cap * 2); m->queued = alloc(m->cap * 2);
  m->pack0 = alloc(m->cap * 8); m->pack1 = alloc(m->cap * 8);
  for(int i = 0; i < m->cap; i++){ m->kA[i] = 4294967295u; m->proven[i] = -1; m->exact[i] = -1; m->aborted[i] = -1; m->queued[i] = -1; }
}
static void memoReset(Memo *m){
  m->count = 0;
  for(int i = 0; i < m->cap; i++){ m->kA[i] = 4294967295u; m->proven[i] = -1; m->exact[i] = -1; m->aborted[i] = -1; m->queued[i] = -1; }
}
static int memoGrow(Memo *m){
  if(m->cap >= 65536) return 0;
  int cap = m->cap * 2, mask = cap - 1;
  u32 *kA = alloc(cap * 4); u16 *kB = alloc(cap * 2);
  short *proven = alloc(cap * 2), *exact = alloc(cap * 2), *aborted = alloc(cap * 2), *queued = alloc(cap * 2);
  u64 *pack0 = alloc(cap * 8), *pack1 = alloc(cap * 8);
  for(int i = 0; i < cap; i++){ kA[i] = 4294967295u; proven[i] = -1; exact[i] = -1; aborted[i] = -1; queued[i] = -1; }
  for(int i = 0; i < m->cap; i++){
    u32 key = m->kA[i];
    if(key == 4294967295u) continue;
    u32 s = (key * 2654435761u ^ (u32)(m->kB[i] + 1) * 40503u) & mask;
    while(kA[s] != 4294967295u) s = (s + 1) & mask;
    kA[s] = key; kB[s] = m->kB[i];
    proven[s] = m->proven[i]; exact[s] = m->exact[i]; aborted[s] = m->aborted[i]; queued[s] = m->queued[i];
    pack0[s] = m->pack0[i]; pack1[s] = m->pack1[i];
  }
  m->cap = cap; m->mask = mask; m->kA = kA; m->kB = kB;
  m->proven = proven; m->exact = exact; m->aborted = aborted; m->queued = queued;
  m->pack0 = pack0; m->pack1 = pack1;
  return 1;
}
// Returns slot for (keyCE,kb); inserts when insert=1. -1 when absent (or full and absent).
static int memoSlot(Memo *m, u32 keyCE, int kb, int insert){
  u32 s = (keyCE * 2654435761u ^ (u32)(kb + 1) * 40503u) & m->mask;
  for(;;){
    u32 k = m->kA[s];
    if(k == keyCE && m->kB[s] == kb) return (int)s;
    if(k == 4294967295u){
      if(!insert) return -1;
      if(m->count * 10 > m->cap * 7){
        if(memoGrow(m)) return memoSlot(m, keyCE, kb, insert);
        if(m->count >= m->cap - 1) return -1;
      }
      m->kA[s] = keyCE; m->kB[s] = kb; m->count++;
      return (int)s;
    }
    s = (s + 1) & m->mask;
  }
}
static void memoPackSeq(Memo *m, int slot){
  u64 p0 = 0, p1 = 0;
  for(int i = 0; i < p2TailLen; i++){
    u64 dgt = (u64)(p2Tail[i] + 1);
    if(i < 12) p0 |= dgt << (5 * i); else p1 |= dgt << (5 * (i - 12));
  }
  m->pack0[slot] = p0; m->pack1[slot] = p1;
}
static void memoUnpackSeq(Memo *m, int slot, int len){
  for(int i = 0; i < len; i++){
    if(i < 12) p2Tail[i] = (u8)(((m->pack0[slot] >> (5 * i)) & 31) - 1);
    else p2Tail[i] = (u8)(((m->pack1[slot] >> (5 * (i - 12))) & 31) - 1);
  }
  p2TailLen = len;
}

typedef struct { int cp, ep, sp, last, L1, abortedCap, prefixLen; u8 path[17]; u8 prefix[4]; } Retry;
typedef struct Dir Dir;
struct Dir {
  int inv;
  int twist0, flip0, slice0, cp0, u10, u20, eA0, eB0, d1min, lbRoot, pdbH0;
  u8 ep0[12], eo0[12];
  Memo memoStorage; Memo *memo;
  Retry *retries; int retryN, retryCap;
  // premove state: prefix applied to this dir's root cube (zero length for ordinary dirs).
  // Deep dirs are the kept premove searches of an ordinary dir; they share its endpoint
  // memo and report improvements back to it through the parent pointer.
  u8 prefix[4]; int prefixLen;
  Dir *parent;
  Dir *deep[24]; int deepN, deepDone, pmDone;
  int pmCand, pmQuick, pmQuickImp, pmQuickFound, pmBestQt; u64 pmNodes;
  int lastImpPrefix, lastImpL1;
  int proven, stalledBest, bestFound, minBound;
  u64 nodes; int endpoints;
  // stage-8 lean enumeration state (stack persists across slices; one level at a time)
  int enumL1, enumActive, eSp;
  int eIdx[17];
  // sampling state
  u32 seedBase, seedNow;
  int passSeed, passNextL1, ranThisPass;
  int curL1, sp, levelActive, levelUnresolved, passCompleted;
  int sEst[17];
  u64 levelP1Start, p1Nodes;
  u8 levelDone[17];
  u64 lvlNodes[17];
  int lvlEp[17];
  u8 path[17];
  int sTwist[17], sFlip[17], sSlice[17], sCp[17], sU1[17], sU2[17], sEA[17], sEB[17], sLast[17], sLb[17], sIdx[17], sCnt[17];
  int sDense[17]; // symmetry class of (sTwist,sFlip) when the exact table is on
  int sEpc[17], sSpc[17];
  u8 epSt[17 * 12 + 16];
  int cMv[17 * 18], cTw[17 * 18], cFl[17 * 18], cSl[17 * 18], cCp[17 * 18], cU1[17 * 18], cU2[17 * 18], cEA[17 * 18], cEB[17 * 18], cLb[17 * 18], cOrd[17 * 18];
  int cEpc[17 * 18], cSpc[17 * 18];
};
typedef struct {
  Dir dirs[2];
  int ready, lbMin, lbMax, proven;
  u8 bestMoves[32]; int bestLenLocal;
  int bestPrefixLen, bestL1;
  u64 nodes; int endpoints;
} Slot;
#define MAXSLOTS 30
static Slot slots[MAXSLOTS];
static Slot *curSlot = 0;
static Dir *curDir = 0;
static Dir scratchDir;

static int mergeSeq(const u8 *in, int n, u8 *out){
  int o = 0;
  for(int i = 0; i < n; i++){
    int m = in[i], f = m / 3;
    if(o > 0 && out[o - 1] / 3 == f){
      int combined = (out[o - 1] % 3) + 1 + (m % 3) + 1;
      if(combined % 4 == 0) o--;
      else out[o - 1] = f * 3 + (combined % 4) - 1;
    } else out[o++] = m;
  }
  return o;
}
// Records a finished solution for the current root cube: sol[0..slen) is the merged
// phase-1 + phase-2 sequence of that cube. The premove prefix (if any) is merged in front
// for the true total; the memo tail stays the part after the phase-1 seam, which depends
// only on the endpoint and its last phase-1 face, so premove searches can share the memo.
static int recordSolution(const u8 *sol, int slen, int L1){
  p2TailLen = slen - L1;
  for(int i = 0; i < p2TailLen; i++) p2Tail[i] = sol[L1 + i];
  u8 full[96];
  int fn = 0;
  for(int i = 0; i < recPrefixLen; i++) full[fn++] = recPrefix[i];
  for(int i = 0; i < slen; i++) full[fn++] = sol[i];
  u8 merged[96];
  int len = mergeSeq(full, fn, merged);
  if(len < curDir->bestFound){
    curDir->bestFound = len;
    curDir->lastImpPrefix = recPrefixLen; curDir->lastImpL1 = L1;
    if(curDir->parent && len < curDir->parent->bestFound){
      curDir->parent->bestFound = len;
      curDir->parent->lastImpPrefix = recPrefixLen; curDir->parent->lastImpL1 = L1;
    }
  }
  if(len < bestLenRun){
    bestLenRun = len;
    if(len < curSlot->bestLenLocal){
      curSlot->bestLenLocal = len;
      curSlot->bestPrefixLen = recPrefixLen; curSlot->bestL1 = L1;
      if(curDir->inv){
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = INV_MOVE[merged[len - 1 - i]];
      } else {
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = merged[i];
      }
    }
  }
  return len;
}
// Records path1[0..L1) + path2[0..depth2) + mitmSeq[0..mitmLen); returns merged length.
static int recordCandidate(int L1, int depth2, int mitmLen){
  u8 cand[96];
  int n = 0;
  for(int i = 0; i < L1; i++) cand[n++] = path1[i];
  for(int i = 0; i < depth2; i++) cand[n++] = path2[i];
  for(int i = 0; i < mitmLen; i++) cand[n++] = mitmSeq[i];
  u8 sol[96];
  int slen = mergeSeq(cand, n, sol);
  return recordSolution(sol, slen, L1);
}
// Records an endpoint solution from memo: path1[0..L1) + p2Tail.
static int recordFromTail(int L1){
  u8 cand[96];
  int n = 0;
  for(int i = 0; i < L1; i++) cand[n++] = path1[i];
  for(int i = 0; i < p2TailLen; i++) cand[n++] = p2Tail[i];
  u8 sol[96];
  int slen = mergeSeq(cand, n, sol);
  return recordSolution(sol, slen, L1);
}

// Naked phase 2: IDA* over corner/edge/slice-perm coordinates. The node bound is the max of
// the two exact single-coordinate phase-2 distances; the MITM table closes any node whose
// bound is within its depth. Children are tried in bound order (or fixed NEXT2 order).
static int phase2DFS(int depth, int cp, int ep, int sp, int last, int lambda, int L1){
  nodeClock++;
  statP2++;
  if(nodeClock >= sliceEnd){ sliceAbort = 1; return 0; }
  if(++p2sub > p2Subcap){ p2Abort = 1; return 0; }
  int lb = cornerSlice[cp * 24 + sp];
  int lb2 = edgeSlice[ep * 24 + sp]; if(lb2 > lb) lb = lb2;
  if(depth + lb > lambda) return 0;
  if(lb == 0){ recordCandidate(L1, depth, 0); return 1; }
  if(lb <= cfgMitmDepth){
    statMitmLook++;
    i64 packed = mitmLookup(cp, ep, sp);
    if(packed >= 0){
      statMitmHit++;
      int ml = mitmDecode((u64)packed);
      if(depth + ml > lambda) return 0;
      if(ml == 0 || mitmSeq[0] / 3 != last){ recordCandidate(L1, depth, ml); return 1; }
    }
  }
  const u8 *next = NEXT2[last];
  int n = NEXT2N[last];
  const u16 *cm = &cornerMove[cp * 18], *em = &edgeMove[ep * 18], *sm = &slicePermMove[sp * 18];
  if(cfgP2Order == 0){
    for(int k = 0; k < n; k++){
      int m = next[k];
      path2[depth] = m;
      if(phase2DFS(depth + 1, cm[m], em[m], sm[m], m / 3, lambda, L1)) return 1;
      if(sliceAbort || p2Abort) return 0;
    }
    return 0;
  }
  int cM[10], cC[10], cE[10], cS[10], cL[10], ord[10];
  int cnt = 0;
  for(int k = 0; k < n; k++){
    int m = next[k];
    int ccp = cm[m], cep = em[m], csp = sm[m];
    int s1 = cornerSlice[ccp * 24 + csp], s2 = edgeSlice[cep * 24 + csp];
    int cl = s1 > s2 ? s1 : s2;
    if(depth + 1 + cl > lambda) continue;
    cM[cnt] = m; cC[cnt] = ccp; cE[cnt] = cep; cS[cnt] = csp; cL[cnt] = cl; ord[cnt] = cnt; cnt++;
  }
  for(int i = 1; i < cnt; i++){
    int v = ord[i], sv = cL[v], j = i - 1;
    while(j >= 0 && cL[ord[j]] > sv){ ord[j + 1] = ord[j]; j--; }
    ord[j + 1] = v;
  }
  for(int i = 0; i < cnt; i++){
    int k = ord[i];
    path2[depth] = cM[k];
    if(phase2DFS(depth + 1, cC[k], cE[k], cS[k], cM[k] / 3, lambda, L1)) return 1;
    if(sliceAbort || p2Abort) return 0;
  }
  return 0;
}
// 1 = exact optimum recorded, 0 = proven no improvement at cap, -1 = slice abort, -2 = subcap abort.
static int solvePhase2(int cp, int ep, int sp, int last, int L1, int slot, int lb2){
  int cap = effBest() - L1 - 1;
  p2sub = 0; p2Abort = 0;
  int proven = slot >= 0 ? curDir->memo->proven[slot] : -1;
  int lambda = lb2 > proven + 1 ? lb2 : proven + 1;
  for(; lambda <= cap; lambda++){
    int found = phase2DFS(0, cp, ep, sp, last, lambda, L1);
    if(sliceAbort){ if(slot >= 0) curDir->memo->proven[slot] = lambda - 1; return -1; }
    if(p2Abort){ if(slot >= 0){ curDir->memo->proven[slot] = lambda - 1; curDir->memo->aborted[slot] = cap; } return -2; }
    if(found){
      if(slot >= 0){ curDir->memo->exact[slot] = p2TailLen; memoPackSeq(curDir->memo, slot); curDir->memo->aborted[slot] = -1; }
      return 1;
    }
    if(slot >= 0) curDir->memo->proven[slot] = lambda;
  }
  return 0;
}
static void pushRetry(Dir *dir, int slot, int cp, int ep, int sp, int last, int L1, int abortedCap){
  if(slot >= 0 && dir->memo->queued[slot] >= 0) return;
  if(dir->retryN == dir->retryCap){
    dir->retryCap = dir->retryCap ? dir->retryCap * 2 : 64;
    Retry *nr = alloc(dir->retryCap * sizeof(Retry));
    if(dir->retries) memcpy(nr, dir->retries, dir->retryN * sizeof(Retry));
    dir->retries = nr;
  }
  Retry *r = &dir->retries[dir->retryN++];
  r->cp = cp; r->ep = ep; r->sp = sp; r->last = last; r->L1 = L1; r->abortedCap = abortedCap;
  for(int i = 0; i < L1; i++) r->path[i] = path1[i];
  r->prefixLen = dir->prefixLen;
  for(int i = 0; i < 4; i++) r->prefix[i] = dir->prefix[i];
  if(slot >= 0) dir->memo->queued[slot] = abortedCap;
}
// Endpoint at depth d of the current level: rebuild edges from the path, memo-check, finish.
static void handleEndpoint(Dir *dir, int d){
  statEpSeen++;
  int L1 = d;
  if(d > 0 && IN2[dir->path[d - 1]]) return;
  int cap = effBest() - L1 - 1;
  if(cap < 0) return;
  if(cfgEndpointOff) return;
  for(int i = 0; i < L1; i++) path1[i] = dir->path[i];
  int cp = dir->sCp[d];
  int epc, spc;
  if(dir->sEpc[d] >= 0){ epc = dir->sEpc[d]; spc = dir->sSpc[d]; }
  else {
    const u8 *ep = &dir->epSt[d * 12];
    epc = rankEp8(ep); spc = rankSp4(ep);
  }
  int lb2 = cornerSlice[cp * 24 + spc];
  int lb2e = edgeSlice[epc * 24 + spc]; if(lb2e > lb2) lb2 = lb2e;
  int tb = dir->prefixLen + L1 + lb2 - (dir->prefixLen ? 2 : 0);
  if(tb < dir->minBound) dir->minBound = tb;
  if(dir->parent && tb < dir->parent->minBound) dir->parent->minBound = tb;
  if(lb2 > cap) return;
  if(!dir->memo->ready) memoInit(dir->memo);
  Memo *memo = dir->memo;
  int last = d == 0 ? 6 : dir->path[d - 1] / 3;
  int slot = memoSlot(memo, (u32)cp * 40320 + epc, spc * 7 + last, 1);
  if(slot >= 0 && memo->exact[slot] >= 0){
    int e = memo->exact[slot];
    if(L1 + e < effBest()){ memoUnpackSeq(memo, slot, e); recordFromTail(L1); }
    return;
  }
  if(slot >= 0 && memo->proven[slot] >= cap) return;
  if(slot >= 0 && memo->aborted[slot] >= 0 && cap >= memo->aborted[slot]){
    pushRetry(dir, slot, cp, epc, spc, last, L1, memo->aborted[slot]);
    dir->levelUnresolved = 1;
    return;
  }
  dir->endpoints++; if(dir->parent) dir->parent->endpoints++;
  curSlot->endpoints++; statP2Calls++;
  int r = solvePhase2(cp, epc, spc, last, L1, slot, lb2);
  if(r == -1){
    dir->levelUnresolved = 1;
    if(slot >= 0){ memo->aborted[slot] = cap + 1; pushRetry(dir, slot, cp, epc, spc, last, L1, cap + 1); }
    return;
  }
  if(r == -2){
    dir->levelUnresolved = 1;
    if(slot >= 0) pushRetry(dir, slot, cp, epc, spc, last, L1, cap);
    return;
  }
}
static void processRetries(Dir *dir){
  if(dir->retryN == 0) return;
  Memo *memo = dir->memo;
  int keep = 0;
  for(int i = 0; i < dir->retryN; i++){
    Retry *e = &dir->retries[i];
    if(sliceAbort){ dir->retries[keep++] = *e; continue; }
    recPrefix = e->prefix; recPrefixLen = e->prefixLen;
    int cap = effBest() - e->L1 - 1;
    int slot = memoSlot(memo, (u32)e->cp * 40320 + e->ep, e->sp * 7 + e->last, 0);
    int drop = 0;
    if(cap < 0) drop = 1;
    else if(slot >= 0 && memo->exact[slot] >= 0){
      int ex = memo->exact[slot];
      if(e->L1 + ex < effBest()){
        for(int j = 0; j < e->L1; j++) path1[j] = e->path[j];
        memoUnpackSeq(memo, slot, ex);
        recordFromTail(e->L1);
      }
      drop = 1;
    } else if(slot >= 0 && memo->proven[slot] >= cap) drop = 1;
    else if(cap < e->abortedCap){
      for(int j = 0; j < e->L1; j++) path1[j] = e->path[j];
      int lb2 = cornerSlice[e->cp * 24 + e->sp];
      int lb2e = edgeSlice[e->ep * 24 + e->sp]; if(lb2e > lb2) lb2 = lb2e;
      dir->endpoints++; curSlot->endpoints++; statP2Calls++;
      int r = solvePhase2(e->cp, e->ep, e->sp, e->last, e->L1, slot, lb2);
      if(r == -1){ /* slice abort: keep */ }
      else if(r == -2){ e->abortedCap = cap; if(slot >= 0) memo->queued[slot] = cap; }
      else drop = 1;
    }
    if(drop){ if(slot >= 0) memo->queued[slot] = -1; }
    else dir->retries[keep++] = *e;
  }
  dir->retryN = keep;
  recPrefix = dir->prefix; recPrefixLen = dir->prefixLen;
}

// Naked child generation: prune on dist1 first (combined move rows checked before any move
// lookup, or direct pair lookups), then on the corner/edge ball bounds; order by
// dist1*8 + ball + seeded noise from a small table.
static void genChildren(Dir *dir, int d){
  int L1 = dir->curL1;
  int eb = effBest();
  int rem1 = L1 - d - 1;
  int twist = dir->sTwist[d], flip = dir->sFlip[d], slice = dir->sSlice[d], cp = dir->sCp[d];
  int u1 = dir->sU1[d], u2 = dir->sU2[d];
  int b = d * 18;
  const u16 *tm = &twistMove[twist * 18], *fm = &flipMove[flip * 18], *sm = &sliceMove[slice * 18], *cm = &cornerMove[cp * 18];
  const u16 *u1m = &urtoulMove[u1 * 18], *u2m = &ubtodfMove[u2 * 18];
  const u8 *tsRow = cfgPruneMode == 0 ? &tsMovePrun[(twist * 495 + slice) * 18] : 0;
  const u8 *fsRow = cfgPruneMode == 0 ? &fsMovePrun[(flip * 495 + slice) * 18] : 0;
  const u32 *tpRow = cfgPruneMode == 2 ? &tsPack[(twist * 495 + slice) * 18] : 0;
  const u16 *fpRow = cfgPruneMode == 2 ? &fsPack[(flip * 495 + slice) * 18] : 0;
  const u8 *lbRow = lvlBound[rem1];
  const u8 *beRow = ballE3[rem1];
  const u8 *be2Row = ballE3u2[rem1];
  const u8 *next = NEXT1[dir->sLast[d]];
  int nn = NEXT1N[dir->sLast[d]];
  int eA = dir->sEA[d], eB = dir->sEB[d];
  const u32 *rtA = cfgUsePDB >= 2 ? &rankTrans[(eA >> 6) * 18] : 0;
  const u8 *dbA = cfgUsePDB >= 2 ? &deltaBits[(eA >> 6) * 18] : 0;
  const u32 *rtB = cfgUsePDB >= 2 ? &rankTrans[(eB >> 6) * 18] : 0;
  const u8 *dbB = cfgUsePDB >= 2 ? &deltaBits[(eB >> 6) * 18] : 0;
  int amp = cfgNoiseAmp;
  u32 seedD = dir->seedNow ^ (u32)(d * 0x27D4EB2Fu);
  int scores[18];
  int cnt = 0;
  for(int k = 0; k < nn; k++){
    int m = next[k];
    int d1c, ct, cf, cs;
    if(cfgPruneMode == 2){
      u32 tp = tpRow[m];
      d1c = (tp >> 21) & 31;
      if(d1c > rem1) continue;
      u16 fp = fpRow[m];
      int v = (fp >> 11) & 31; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
      ct = tp & 4095; cs = (tp >> 12) & 511; cf = fp & 2047;
    } else if(cfgPruneMode == 0){
      d1c = tsRow[m];
      if(d1c > rem1) continue;
      int v = fsRow[m]; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
      ct = tm[m]; cf = fm[m]; cs = sm[m];
    } else {
      ct = tm[m]; cs = sm[m];
      d1c = twistSlice[ct * 495 + cs];
      if(d1c > rem1) continue;
      cf = fm[m];
      int v = flipSlice[cf * 495 + cs]; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
    }
    if(cfgUseFT == 1){
      int v = flipTwist[ct * 2048 + cf];
      if(v > d1c){ d1c = v; if(d1c > rem1) continue; }
    }
    int ccp = cm[m];
    int lb = cfgUseLvl ? lbRow[ccp] : 0;
    int cu1 = 0, cu2 = 0;
    if(cfgUseEdge || cfgUseFE || cfgScoreMode == 3 || cfgUseCU){
      cu1 = u1m[m]; cu2 = u2m[m];
      if(cfgUseEdge){
        int e1 = (cfgUseJB & 1) ? ballTU[rem1][ct * 1320 + cu1] : beRow[cu1]; if(e1 > lb) lb = e1;
        int e2 = (cfgUseJB & 1) ? ballFU[rem1][cf * 1320 + cu2] : be2Row[cu2]; if(e2 > lb) lb = e2;
        if(cfgUseJB & 2){
          int e3 = ballSU1[rem1][cs * 1320 + cu1]; if(e3 > lb) lb = e3;
          int e4 = ballSU2[rem1][cs * 1320 + cu2]; if(e4 > lb) lb = e4;
        }
      }
    }
    int hC = 0, hA = 0, hB = 0, ceA = 0, ceB = 0;
    if(cfgUsePDB){
      hC = pdbGet(cornerPDB, (u32)ccp * 2187 + ct);
      int plb = hC - rem1; if(plb > lb) lb = plb;
    }
    if(cfgUsePDB >= 2){
      ceA = (int)((rtA[m] << 6) | ((eA & 63) ^ dbA[m]));
      ceB = (int)((rtB[m] << 6) | ((eB & 63) ^ dbB[m]));
      hA = pdbGet(edgePDB, ceA);
      hB = pdbGet(edgePDBB, ceB);
      int plb = hA - rem1; if(plb > lb) lb = plb;
      plb = hB - rem1; if(plb > lb) lb = plb;
    }
    if(L1 + lb >= eb) continue;
    if(cfgUseCU){
      if(d + 1 + cuBound1[ccp * 1320 + cu1] >= eb) continue;
      if(d + 1 + cuBound2[ccp * 1320 + cu2] >= eb) continue;
    }
    int score;
    if(cfgScoreMode == 1) score = lb * 8 + d1c;
    else if(cfgScoreMode == 2 || cfgScoreMode == 4){
      int est = L1 + lb;
      int estP = d + 1 + hC; if(estP > est) est = estP;
      if(cfgScoreMode == 4){
        int eA2 = d + 1 + hA; if(eA2 > est) est = eA2;
        int eB2 = d + 1 + hB; if(eB2 > est) est = eB2;
      }
      score = est * 8 + d1c;
    } else if(cfgScoreMode == 3){
      // Edge-triple relaxations estimate the total directly: fE/pdbSU bound the moves to a
      // G1 endpoint plus that endpoint's edge phase-2 distance.
      int est = L1 + lb;
      int ef = d + 1 + fE[cu1 * 1320 + cu2]; if(ef > est) est = ef;
      int g2 = d + 1 + pdbSU1[cs * 1320 + cu1]; if(g2 > est) est = g2;
      int g3 = d + 1 + pdbSU2[cs * 1320 + cu2]; if(g3 > est) est = g3;
      if(est >= eb) continue;
      score = est * 8 + d1c;
    } else score = d1c * 8 + lb;
    if(amp) score += noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & amp;
    int cEpcV = -1, cSpcV = -1;
    if(rem1 == 0 && cfgLookahead >= 1){
      // Endpoint child: exact phase-2 bound from the tracked edge permutation.
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      cEpcV = rankEp8(epC); cSpcV = rankSp4(epC);
      int lb2 = cornerSlice[ccp * 24 + cSpcV];
      int lb2e = edgeSlice[cEpcV * 24 + cSpcV]; if(lb2e > lb2) lb2 = lb2e;
      int tb = dir->prefixLen + L1 + lb2 - (dir->prefixLen ? 2 : 0);
      if(tb < dir->minBound) dir->minBound = tb;
      if(dir->parent && tb < dir->parent->minBound) dir->parent->minBound = tb;
      if(lb2 > eb - L1 - 1) continue;
      score = lb2 * 8 + lb + (amp ? (noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & amp) : 0);
    } else if(rem1 == 1 && cfgLookahead >= 2){
      // Penultimate child: prune (and optionally order) by the best exact endpoint bound below.
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      int minLb2 = 99;
      const u8 *next2 = NEXT1[m / 3];
      int nn2 = NEXT1N[m / 3];
      for(int k2 = 0; k2 < nn2; k2++){
        int m2 = next2[k2];
        if(IN2[m2]) continue;
        if(twistMove[ct * 18 + m2] || flipMove[cf * 18 + m2] || sliceMove[cs * 18 + m2]) continue;
        int gcp = cornerMove[ccp * 18 + m2];
        u8 epG[16];
        permEp16(epG, epC, m2);
        int gepc = rankEp8(epG), gspc = rankSp4(epG);
        int lb2 = cornerSlice[gcp * 24 + gspc];
        int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
        if(lb2 < minLb2) minLb2 = lb2;
      }
      if(minLb2 > eb - L1 - 1) continue;
      if(cfgLookahead >= 3) score = minLb2 * 8 + lb + (amp ? (noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & amp) : 0);
    } else if(rem1 == 2 && cfgLookahead >= 4){
      // Grandparent child: prune when no endpoint two moves below has an exact phase-2
      // bound within the cap. The scan exits early on the first endpoint that survives.
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      int cap2 = eb - L1 - 1;
      int minLb2 = 99;
      const u8 *next2 = NEXT1[m / 3];
      int nn2 = NEXT1N[m / 3];
      for(int k2 = 0; k2 < nn2 && minLb2 > cap2; k2++){
        int m2 = next2[k2];
        int ct2 = twistMove[ct * 18 + m2], cf2 = flipMove[cf * 18 + m2], cs2 = sliceMove[cs * 18 + m2];
        if(dist1GtPair(ct2, cf2, cs2, 1)) continue;
        int ccp2 = cornerMove[ccp * 18 + m2];
        u8 epG[16];
        permEp16(epG, epC, m2);
        const u8 *next3 = NEXT1[m2 / 3];
        int nn3 = NEXT1N[m2 / 3];
        for(int k3 = 0; k3 < nn3; k3++){
          int m3 = next3[k3];
          if(IN2[m3]) continue;
          if(twistMove[ct2 * 18 + m3] || flipMove[cf2 * 18 + m3] || sliceMove[cs2 * 18 + m3]) continue;
          int gcp = cornerMove[ccp2 * 18 + m3];
          u8 epE[16];
          permEp16(epE, epG, m3);
          int gepc = rankEp8(epE), gspc = rankSp4(epE);
          int lb2 = cornerSlice[gcp * 24 + gspc];
          int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
          if(lb2 < minLb2) minLb2 = lb2;
          if(minLb2 <= cap2) break;
        }
      }
      if(minLb2 > cap2) continue;
      if(cfgLookahead >= 5) score = minLb2 * 8 + lb + (amp ? (noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & amp) : 0);
    }
    int j = b + cnt;
    dir->cMv[j] = m; dir->cTw[j] = ct; dir->cFl[j] = cf; dir->cSl[j] = cs; dir->cCp[j] = ccp;
    dir->cU1[j] = cu1; dir->cU2[j] = cu2; dir->cEA[j] = ceA; dir->cEB[j] = ceB; dir->cLb[j] = lb;
    dir->cEpc[j] = cEpcV; dir->cSpc[j] = cSpcV;
    scores[cnt] = score;
    cnt++;
  }
  dir->sCnt[d] = cnt;
  if(cfgOrder == 0){
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = i;
  } else if(cfgOrder == 1){
    int ord[18];
    for(int i = 0; i < cnt; i++) ord[i] = i;
    for(int i = 1; i < cnt; i++){
      int v = ord[i], sv = scores[v], j = i - 1;
      while(j >= 0 && scores[ord[j]] > sv){ ord[j + 1] = ord[j]; j--; }
      ord[j + 1] = v;
    }
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = ord[i];
  } else {
    // Counting sort over the observed score span (stable, same order as insertion sort).
    if(cnt == 0){ dir->sIdx[d] = 0; return; }
    int mn = scores[0], mx = scores[0];
    for(int i = 1; i < cnt; i++){ if(scores[i] < mn) mn = scores[i]; if(scores[i] > mx) mx = scores[i]; }
    int span = mx - mn + 1;
    for(int i = 0; i < span; i++) bcBuf[i] = 0;
    for(int i = 0; i < cnt; i++) bcBuf[scores[i] - mn]++;
    int pos = 0;
    for(int i = 0; i < span; i++){ int c = bcBuf[i]; bcBuf[i] = pos; pos += c; }
    for(int i = 0; i < cnt; i++) dir->cOrd[b + bcBuf[scores[i] - mn]++] = i;
  }
  dir->sIdx[d] = 0;
}
static void startLevel(Dir *dir, int L1){
  dir->curL1 = L1;
  dir->sp = 1;
  dir->levelActive = 1;
  dir->levelUnresolved = 0;
  dir->levelP1Start = dir->p1Nodes;
  dir->sTwist[0] = dir->twist0; dir->sFlip[0] = dir->flip0; dir->sSlice[0] = dir->slice0; dir->sCp[0] = dir->cp0;
  dir->sU1[0] = dir->u10; dir->sU2[0] = dir->u20;
  dir->sEA[0] = dir->eA0; dir->sEB[0] = dir->eB0;
  dir->sEpc[0] = -1; dir->sSpc[0] = -1;
  for(int i = 0; i < 12; i++) dir->epSt[i] = dir->ep0[i];
  dir->sLast[0] = 6; dir->sLb[0] = 0; dir->sIdx[0] = -1; dir->sCnt[0] = 0;
  dir->seedNow = dir->seedBase ^ (u32)dir->passSeed * 2654435761u ^ (u32)L1 * 40503u;
}
// Per-level caps: shallow levels complete cheaply and are allowed to finish; deep levels
// (where good endpoints need a near-perfect phase 2) get tight caps and rely on re-dives.
static u64 capForLevel(int L1){
  u64 base = (u64)cfgLevelCap;
  if(L1 <= 12) return base * 8;
  if(L1 == 13) return base * 16;
  if(L1 == 14) return base * 4;
  if(L1 == 15) return base;
  return base / 2;
}
// Runs the current level until its stack empties (level proven when no endpoint is left
// unresolved), the per-level cap aborts it (stack discarded; next pass re-dives), or the
// slice ends (stack kept for resume).
static void runLevelSlice(Dir *dir){
  while(dir->sp > 0){
    int d = dir->sp - 1;
    if(dir->sIdx[d] == -1){
      if(nodeClock >= sliceEnd){ sliceAbort = 1; return; }
      if(dir->p1Nodes - dir->levelP1Start >= capForLevel(dir->curL1)){ dir->sp = 0; dir->levelActive = 0; return; }
      nodeClock++;
      statP1++;
      dir->p1Nodes++;
      dir->lvlNodes[dir->curL1]++;
      int rem = dir->curL1 - d;
      if(rem == 0){
        dir->lvlEp[dir->curL1]++;
        handleEndpoint(dir, d);
        dir->sp--;
        if(sliceAbort) return;
        continue;
      }
      if(dir->curL1 + dir->sLb[d] >= effBest()){ dir->sp--; continue; }
      if(cfgUseFT == 2 && flipTwist[dir->sTwist[d] * 2048 + dir->sFlip[d]] > rem){ dir->sp--; continue; }
      if(cfgUseFE){
        int fe = fE[dir->sU1[d] * 1320 + dir->sU2[d]] - rem;
        int g2 = (cfgUseJB & 2) ? ballSU1[rem][dir->sSlice[d] * 1320 + dir->sU1[d]] : pdbSU1[dir->sSlice[d] * 1320 + dir->sU1[d]] - rem; if(g2 > fe) fe = g2;
        int g3 = (cfgUseJB & 2) ? ballSU2[rem][dir->sSlice[d] * 1320 + dir->sU2[d]] : pdbSU2[dir->sSlice[d] * 1320 + dir->sU2[d]] - rem; if(g3 > fe) fe = g3;
        if(cfgUseJB & 1){
          int g4 = ballTU[rem][dir->sTwist[d] * 1320 + dir->sU1[d]]; if(g4 > fe) fe = g4;
          int g5 = ballFU[rem][dir->sFlip[d] * 1320 + dir->sU2[d]]; if(g5 > fe) fe = g5;
        }
        if(dir->curL1 + fe >= effBest()){ dir->sp--; continue; }
      }
      if(cfgUseCU){
        int eb2 = effBest();
        if(d + cuBound1[dir->sCp[d] * 1320 + dir->sU1[d]] >= eb2){ dir->sp--; continue; }
        if(d + cuBound2[dir->sCp[d] * 1320 + dir->sU2[d]] >= eb2){ dir->sp--; continue; }
      }
      genChildren(dir, d);
      if(dir->sCnt[d] == 0) dir->sp--;
      continue;
    }
    if(dir->sIdx[d] < dir->sCnt[d]){
      int b = d * 18;
      int k = dir->cOrd[b + dir->sIdx[d]++];
      int nd = d + 1;
      dir->path[d] = dir->cMv[b + k];
      dir->sTwist[nd] = dir->cTw[b + k]; dir->sFlip[nd] = dir->cFl[b + k]; dir->sSlice[nd] = dir->cSl[b + k];
      dir->sCp[nd] = dir->cCp[b + k]; dir->sU1[nd] = dir->cU1[b + k]; dir->sU2[nd] = dir->cU2[b + k];
      dir->sEA[nd] = dir->cEA[b + k]; dir->sEB[nd] = dir->cEB[b + k]; dir->sLb[nd] = dir->cLb[b + k];
      dir->sEpc[nd] = dir->cEpc[b + k]; dir->sSpc[nd] = dir->cSpc[b + k];
      {
        const u8 *q = moveEp[dir->cMv[b + k]];
        for(int i = 0; i < 12; i++) dir->epSt[nd * 12 + i] = dir->epSt[d * 12 + q[i]];
      }
      dir->sLast[nd] = dir->cMv[b + k] / 3; dir->sIdx[nd] = -1;
      dir->sp++;
      continue;
    }
    dir->sp--;
  }
  dir->levelActive = 0;
  if(!dir->levelUnresolved) dir->levelDone[dir->curL1] = 1;
}
// Variable-length total DFS: one tree for every phase-1 length. A node is an endpoint
// whenever twist/flip/slice are all zero; children are pruned and ordered by an estimated
// total (depth + dist1 + ball bound, edge-triple relaxations, pattern databases), so dives
// head for low-total endpoints at whatever depth they live. Passes re-dive under a node cap
// with a fresh noise seed; a completed pass proves no improvement exists.
static void genChildrenTotal(Dir *dir, int d){
  int twist = dir->sTwist[d], flip = dir->sFlip[d], slice = dir->sSlice[d], cp = dir->sCp[d];
  int u1 = dir->sU1[d], u2 = dir->sU2[d];
  int b = d * 18;
  const u16 *tm = &twistMove[twist * 18], *fm = &flipMove[flip * 18], *sm = &sliceMove[slice * 18], *cm = &cornerMove[cp * 18];
  const u16 *u1m = &urtoulMove[u1 * 18], *u2m = &ubtodfMove[u2 * 18];
  const u8 *tsRow = cfgPruneMode == 0 ? &tsMovePrun[(twist * 495 + slice) * 18] : 0;
  const u8 *fsRow = cfgPruneMode == 0 ? &fsMovePrun[(flip * 495 + slice) * 18] : 0;
  const u32 *tpRow = cfgPruneMode == 2 ? &tsPack[(twist * 495 + slice) * 18] : 0;
  const u16 *fpRow = cfgPruneMode == 2 ? &fsPack[(flip * 495 + slice) * 18] : 0;
  const u8 *next = NEXT1[dir->sLast[d]];
  int nn = NEXT1N[dir->sLast[d]];
  int eA = dir->sEA[d], eB = dir->sEB[d];
  const u32 *rtA = cfgUsePDB >= 2 ? &rankTrans[(eA >> 6) * 18] : 0;
  const u8 *dbA = cfgUsePDB >= 2 ? &deltaBits[(eA >> 6) * 18] : 0;
  const u32 *rtB = cfgUsePDB >= 2 ? &rankTrans[(eB >> 6) * 18] : 0;
  const u8 *dbB = cfgUsePDB >= 2 ? &deltaBits[(eB >> 6) * 18] : 0;
  int amp = cfgNoiseAmp;
  u32 seedD = dir->seedNow ^ (u32)(d * 0x27D4EB2Fu);
  int rem16 = 16 - d - 1;
  int scores[18];
  int cnt = 0;
  for(int k = 0; k < nn; k++){
    int m = next[k];
    int d1c, ct, cf, cs;
    if(cfgPruneMode == 2){
      u32 tp = tpRow[m];
      d1c = (tp >> 21) & 31;
      if(d1c > rem16) continue;
      u16 fp = fpRow[m];
      int v = (fp >> 11) & 31; if(v > d1c) d1c = v;
      if(d1c > rem16) continue;
      ct = tp & 4095; cs = (tp >> 12) & 511; cf = fp & 2047;
    } else if(cfgPruneMode == 0){
      d1c = tsRow[m];
      if(d1c > rem16) continue;
      int v = fsRow[m]; if(v > d1c) d1c = v;
      if(d1c > rem16) continue;
      ct = tm[m]; cf = fm[m]; cs = sm[m];
    } else {
      ct = tm[m]; cs = sm[m];
      d1c = twistSlice[ct * 495 + cs];
      if(d1c > rem16) continue;
      cf = fm[m];
      int v = flipSlice[cf * 495 + cs]; if(v > d1c) d1c = v;
      if(d1c > rem16) continue;
    }
    if(cfgUseFT == 1){
      int v = flipTwist[ct * 2048 + cf];
      if(v > d1c){ d1c = v; if(d1c > rem16) continue; }
    }
    int ccp = cm[m];
    int cu1 = u1m[m], cu2 = u2m[m];
    int lb = lvlBound[d1c][ccp];
    int e1 = ballE3[d1c][cu1]; if(e1 > lb) lb = e1;
    int e2 = ballE3u2[d1c][cu2]; if(e2 > lb) lb = e2;
    int est = d + 1 + d1c + lb;
    int ef = d + 1 + fE[cu1 * 1320 + cu2]; if(ef > est) est = ef;
    int g2 = d + 1 + pdbSU1[cs * 1320 + cu1]; if(g2 > est) est = g2;
    int g3 = d + 1 + pdbSU2[cs * 1320 + cu2]; if(g3 > est) est = g3;
    int ceA = 0, ceB = 0;
    if(cfgUsePDB){
      int hC = pdbGet(cornerPDB, (u32)ccp * 2187 + ct);
      int ep2 = d + 1 + hC; if(ep2 > est) est = ep2;
    }
    if(cfgUsePDB >= 2){
      ceA = (int)((rtA[m] << 6) | ((eA & 63) ^ dbA[m]));
      ceB = (int)((rtB[m] << 6) | ((eB & 63) ^ dbB[m]));
      int hA = pdbGet(edgePDB, ceA);
      int ep2 = d + 1 + hA; if(ep2 > est) est = ep2;
      int hB = pdbGet(edgePDBB, ceB);
      ep2 = d + 1 + hB; if(ep2 > est) est = ep2;
    }
    if(est >= effBest()) continue;
    int score = est * 8 + d1c;
    if(amp) score += noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & amp;
    int j = b + cnt;
    dir->cMv[j] = m; dir->cTw[j] = ct; dir->cFl[j] = cf; dir->cSl[j] = cs; dir->cCp[j] = ccp;
    dir->cU1[j] = cu1; dir->cU2[j] = cu2; dir->cEA[j] = ceA; dir->cEB[j] = ceB; dir->cLb[j] = est;
    scores[cnt] = score;
    cnt++;
  }
  dir->sCnt[d] = cnt;
  if(cfgOrder == 0){
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = i;
  } else {
    int ord[18];
    for(int i = 0; i < cnt; i++) ord[i] = i;
    for(int i = 1; i < cnt; i++){
      int v = ord[i], sv = scores[v], j = i - 1;
      while(j >= 0 && scores[ord[j]] > sv){ ord[j + 1] = ord[j]; j--; }
      ord[j + 1] = v;
    }
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = ord[i];
  }
  dir->sIdx[d] = 0;
}
static void startTotal(Dir *dir){
  dir->curL1 = 16;
  dir->sp = 1;
  dir->levelActive = 1;
  dir->levelUnresolved = 0;
  dir->passCompleted = 0;
  dir->levelP1Start = dir->p1Nodes;
  dir->sTwist[0] = dir->twist0; dir->sFlip[0] = dir->flip0; dir->sSlice[0] = dir->slice0; dir->sCp[0] = dir->cp0;
  dir->sU1[0] = dir->u10; dir->sU2[0] = dir->u20;
  dir->sEA[0] = dir->eA0; dir->sEB[0] = dir->eB0;
  dir->sEpc[0] = -1; dir->sSpc[0] = -1;
  for(int i = 0; i < 12; i++) dir->epSt[i] = dir->ep0[i];
  dir->sLast[0] = 6; dir->sLb[0] = 0; dir->sEst[0] = 0; dir->sIdx[0] = -1; dir->sCnt[0] = 0;
  dir->seedNow = dir->seedBase ^ (u32)dir->passSeed * 2654435761u ^ 0x51AB3u;
}
static void runTotalSlice(Dir *dir){
  while(dir->sp > 0){
    int d = dir->sp - 1;
    if(dir->sIdx[d] == -1){
      if(nodeClock >= sliceEnd){ sliceAbort = 1; return; }
      if(dir->p1Nodes - dir->levelP1Start >= (u64)cfgLevelCap){ dir->sp = 0; dir->levelActive = 0; return; }
      nodeClock++;
      statP1++;
      dir->p1Nodes++;
      dir->lvlNodes[16]++;
      if(dir->sTwist[d] == 0 && dir->sFlip[d] == 0 && dir->sSlice[d] == 0){
        dir->lvlEp[16]++;
        handleEndpoint(dir, d);
        if(sliceAbort) return;
      }
      if(d == 16){ dir->sp--; continue; }
      if(dir->sEst[d] >= effBest()){ dir->sp--; continue; }
      if(cfgUseFT == 2 && flipTwist[dir->sTwist[d] * 2048 + dir->sFlip[d]] > 16 - d){ dir->sp--; continue; }
      genChildrenTotal(dir, d);
      if(dir->sCnt[d] == 0) dir->sp--;
      continue;
    }
    if(dir->sIdx[d] < dir->sCnt[d]){
      int b = d * 18;
      int k = dir->cOrd[b + dir->sIdx[d]++];
      int nd = d + 1;
      dir->path[d] = dir->cMv[b + k];
      dir->sTwist[nd] = dir->cTw[b + k]; dir->sFlip[nd] = dir->cFl[b + k]; dir->sSlice[nd] = dir->cSl[b + k];
      dir->sCp[nd] = dir->cCp[b + k]; dir->sU1[nd] = dir->cU1[b + k]; dir->sU2[nd] = dir->cU2[b + k];
      dir->sEA[nd] = dir->cEA[b + k]; dir->sEB[nd] = dir->cEB[b + k];
      dir->sEpc[nd] = -1; dir->sSpc[nd] = -1;
      {
        const u8 *q = moveEp[dir->cMv[b + k]];
        for(int i = 0; i < 12; i++) dir->epSt[nd * 12 + i] = dir->epSt[d * 12 + q[i]];
      }
      dir->sEst[nd] = dir->cLb[b + k]; dir->sLb[nd] = 0;
      dir->sLast[nd] = dir->cMv[b + k] / 3; dir->sIdx[nd] = -1;
      dir->sp++;
      continue;
    }
    dir->sp--;
  }
  dir->levelActive = 0;
  dir->passCompleted = 1;
}
static int levelNeeded(Dir *dir, int L1){
  int eb = effBest();
  if(L1 > 16 || L1 >= eb) return 0;
  if(cfgUseCU){
    if(cuBound1[dir->cp0 * 1320 + dir->u10] >= eb) return 0;
    if(cuBound2[dir->cp0 * 1320 + dir->u20] >= eb) return 0;
  }
  int lb = lvlBound[L1][dir->cp0];
  int e1 = (cfgUseJB & 1) ? ballTU[L1][dir->twist0 * 1320 + dir->u10] : ballE3[L1][dir->u10]; if(e1 > lb) lb = e1;
  int eb2 = (cfgUseJB & 1) ? ballFU[L1][dir->flip0 * 1320 + dir->u20] : ballE3u2[L1][dir->u20]; if(eb2 > lb) lb = eb2;
  int fe = fE[dir->u10 * 1320 + dir->u20] - L1; if(fe > lb) lb = fe;
  int g2 = (cfgUseJB & 2) ? ballSU1[L1][dir->slice0 * 1320 + dir->u10] : pdbSU1[dir->slice0 * 1320 + dir->u10] - L1; if(g2 > lb) lb = g2;
  int g3 = (cfgUseJB & 2) ? ballSU2[L1][dir->slice0 * 1320 + dir->u20] : pdbSU2[dir->slice0 * 1320 + dir->u20] - L1; if(g3 > lb) lb = g3;
  if(L1 + lb >= eb) return 0;
  return 1;
}
static int allLevelsDone(Dir *dir){
  int L1max = effBest() - 1; if(L1max > 16) L1max = 16;
  for(int L1 = dir->d1min; L1 <= L1max; L1++){
    if(!dir->levelDone[L1] && levelNeeded(dir, L1)) return 0;
  }
  return 1;
}
static void runDir(Dir *dir, u64 slice){
  curDir = dir;
  recPrefix = dir->prefix; recPrefixLen = dir->prefixLen;
  sliceEnd = nodeClock + slice;
  sliceAbort = 0;
  p2Subcap = cfgP2Subcap;
  u64 start = nodeClock;
  if(dir->lbRoot >= effBest()){ dir->proven = 1; return; }
  processRetries(dir);
  if(cfgTotal){
    while(nodeClock < sliceEnd && !sliceAbort){
      if(!dir->levelActive) startTotal(dir);
      runTotalSlice(dir);
      if(sliceAbort) break;
      if(!dir->levelActive){
        if(dir->passCompleted && !dir->levelUnresolved && dir->retryN == 0){ dir->proven = 1; break; }
        dir->passSeed++;
        statPasses++;
      }
    }
    dir->nodes += nodeClock - start;
    curSlot->nodes += nodeClock - start;
    if(effBest() <= dir->lbRoot) dir->proven = 1;
    return;
  }
  while(nodeClock < sliceEnd && !sliceAbort){
    if(!dir->levelActive){
      int L1max = effBest() - 1; if(L1max > 16) L1max = 16;
      if(dir->passNextL1 > L1max){
        dir->passSeed++;
        statPasses++;
        dir->passNextL1 = dir->d1min;
        if(allLevelsDone(dir) && dir->retryN == 0){ dir->proven = 1; break; }
        if(!dir->ranThisPass) break;
        dir->ranThisPass = 0;
        continue;
      }
      int L1 = dir->passNextL1++;
      if(dir->levelDone[L1]) continue;
      if(!levelNeeded(dir, L1)){ dir->levelDone[L1] = 1; continue; }
      dir->ranThisPass = 1;
      startLevel(dir, L1);
    }
    runLevelSlice(dir);
  }
  dir->nodes += nodeClock - start;
  curSlot->nodes += nodeClock - start;
  if(effBest() <= dir->lbRoot) dir->proven = 1;
  else if(allLevelsDone(dir) && dir->retryN == 0) dir->proven = 1;
}

// ---- stage 8: lean exhaustive level enumeration ----
// Iterative DFS over one phase-1 length with minimal per-node work: dist1 prune
// (pair tables plus flipTwist), corner ball bound, exact endpoint lb2 filter and
// ordering at the last level, optional penultimate scan and joint (cp,u) ball
// bound. No noise and no re-dives: the stack persists in the Dir across slices,
// so a level enumerates exactly once and levelDone then means "fully enumerated"
// (phase-2 retries, if any, are flushed by later enumDir calls). Endpoints go
// through the same memo + exact phase-2 path as the sampling search.
static void enumStart(Dir *dir, int L1){
  dir->enumL1 = L1;
  dir->enumActive = 1;
  dir->sTwist[0] = dir->twist0; dir->sFlip[0] = dir->flip0; dir->sSlice[0] = dir->slice0; dir->sCp[0] = dir->cp0;
  dir->sU1[0] = dir->u10; dir->sU2[0] = dir->u20;
  dir->sEpc[0] = -1; dir->sSpc[0] = -1; dir->sLb[0] = 0;
  for(int i = 0; i < 12; i++) dir->epSt[i] = dir->ep0[i];
  dir->sLast[0] = 6;
  dir->eIdx[0] = -1;
  dir->eSp = 1;
}
// Exact phase-2 lower bound for a G1 endpoint from the MITM table: returns the
// exact phase-2 length (<= cfgMitmDepth) or 99 on a table miss (exact length
// above the table depth). exact-1 is a safe lower bound on this endpoint's
// phase-2 contribution (a same-face seam merge can save at most one move, and
// that merged total is reached through a neighbouring endpoint anyway).
static u64 *epLbKeys;
static u8 *epLbVals;
static int endpointExactLB(int gcp, int gepc, int gspc){
  // The same G1 endpoint is reached through many phase-1 paths, so cache the
  // bound by endpoint coordinates. The bound depends only on the endpoint,
  // never on the search direction, so one table serves the whole run.
  if(!epLbKeys){
    epLbKeys = alloc(1 << 17 << 3);
    epLbVals = alloc(1 << 17);
    for(int i = 0; i < (1 << 17); i++) epLbKeys[i] = ~(u64)0;
  }
  u64 key = ((u64)gcp << 29) | ((u64)gepc << 11) | (u64)gspc;
  u32 h = (u32)(key * 0x9E3779B97F4A7C15ULL >> 47) & ((1 << 17) - 1);
  while(epLbKeys[h] != ~(u64)0){
    if(epLbKeys[h] == key) return epLbVals[h];
    h = (h + 1) & ((1 << 17) - 1);
  }
  statMitmLook++;
  i64 packed = mitmLookup(gcp, gepc, gspc);
  int lb;
  if(packed < 0) lb = 99;
  else {
    statMitmHit++;
    int exact = (int)((u64)packed >> 60);
    lb = exact > 0 ? exact - 1 : 0;
  }
  epLbKeys[h] = key;
  epLbVals[h] = (u8)lb;
  return lb;
}
static u64 *scanCacheK1, *scanCacheK2;
static signed char *scanCacheV;
static int scanCacheLookup(int ct, int cf, int cs, int ccp, u8 *ep, int lastFace, int rem, int cap2, u32 *outH){
  if(!scanCacheK1){
    scanCacheK1 = alloc(1 << 21 << 3);
    scanCacheK2 = alloc(1 << 21 << 3);
    scanCacheV = alloc(1 << 21);
    for(int i = 0; i < (1 << 21); i++) scanCacheK1[i] = ~(u64)0;
  }
  u64 epP = 0;
  for(int i = 0; i < 12; i++) epP |= (u64)ep[i] << (4 * i);
  u64 k2 = ((u64)ct << 40) | ((u64)cf << 29) | ((u64)cs << 20) | ((u64)ccp << 4) | (u64)lastFace;
  u32 h = (u32)((epP * 0x9E3779B97F4A7C15ULL ^ k2 * 0xC2B2AE3D27D4EB4FULL) >> 43) & ((1 << 21) - 1);
  *outH = h;
  if(scanCacheK1[h] == epP && scanCacheK2[h] == (k2 | ((u64)(rem * 16 + cap2) << 52))) return scanCacheV[h];
  return -2;
}
static void scanCacheStore(u32 h, int ct, int cf, int cs, int ccp, u8 *ep, int lastFace, int rem, int cap2, int v){
  u64 epP = 0;
  for(int i = 0; i < 12; i++) epP |= (u64)ep[i] << (4 * i);
  u64 k2 = ((u64)ct << 40) | ((u64)cf << 29) | ((u64)cs << 20) | ((u64)ccp << 4) | (u64)lastFace;
  scanCacheK1[h] = epP;
  scanCacheK2[h] = k2 | ((u64)(rem * 16 + cap2) << 52);
  scanCacheV[h] = (signed char)v;
}
static int scanExactRec(int ct, int cf, int cs, int ccp, int cu1, int cu2, u8 *ep, int lastFace, int rem, int thr, int *budget){
  // Minimum of (k + lb2) over G1 endpoints at k <= rem moves below
  // (ct,cf,cs,ccp,cu1,cu2,ep), where lb2 is the strengthened phase-2 bound
  // of the endpoint. An endpoint at k below the child improves the
  // incumbent iff k + lb2 <= thr (thr = cap2 + rem at the top call), so the
  // caller prunes exactly when this minimum exceeds thr. Shallow endpoints
  // (k < rem, including the child itself at k = 0) count: a phase-1 path
  // ends at its first G1 state, so an endpoint state is terminal here too.
  // The ball bounds (best endpoint bound reachable within rem moves in the
  // corner and edge-triple projections) prune whole subtrees before the
  // recursion and order the children cheapest-first. Returns -1 when the
  // visit budget runs out with the minimum still above thr (unknown: the
  // caller must not prune on it).
  int bound0 = ballBestFromC[rem][ccp];
  int bE = ballBestFromE[rem][cu1]; if(bE > bound0) bound0 = bE;
  int bE2 = ballBestFromE2[rem][cu2]; if(bE2 > bound0) bound0 = bE2;
  if(bound0 > thr) return bound0;
  if(ct == 0 && cf == 0 && cs == 0){
    int gspc = rankSp4(ep);
    int lb2 = cornerSlice[ccp * 24 + gspc];
    if(lb2 <= thr + 1){
      int gepc = rankEp8(ep);
      int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
      if(lb2 <= thr + 1){
        statScanEvals++;
        int exLB = endpointExactLB(ccp, gepc, gspc);
        if(exLB > lb2) lb2 = exLB;
      }
    }
    return lb2;
  }
  int best = 99;
  const u8 *next = NEXT1[lastFace];
  int nn = NEXT1N[lastFace];
  if(rem == 1){
    int candM[18], candLb[18], candCp[18], candSpc[18], nc = 0;
    for(int k = 0; k < nn; k++){
      int m = next[k];
      if(IN2[m]) continue;
      if(twistMove[ct * 18 + m] || flipMove[cf * 18 + m] || sliceMove[cs * 18 + m]) continue;
      int gcp = cornerMove[ccp * 18 + m];
      u8 epE[16];
      permEp16(epE, ep, m);
      int gspc = rankSp4(epE);
      int lb2 = cornerSlice[gcp * 24 + gspc];
      if(lb2 <= thr){
        int gepc = rankEp8(epE);
        int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
      }
      candM[nc] = m; candLb[nc] = lb2; candCp[nc] = gcp; candSpc[nc] = gspc; nc++;
    }
    for(int i = 1; i < nc; i++){
      int lm = candM[i], ll = candLb[i], lc = candCp[i], ls = candSpc[i], j = i - 1;
      while(j >= 0 && candLb[j] > ll){ candM[j + 1] = candM[j]; candLb[j + 1] = candLb[j]; candCp[j + 1] = candCp[j]; candSpc[j + 1] = candSpc[j]; j--; }
      candM[j + 1] = lm; candLb[j + 1] = ll; candCp[j + 1] = lc; candSpc[j + 1] = ls;
    }
    for(int i = 0; i < nc; i++){
      int lb2 = candLb[i];
      if(1 + lb2 >= best) break;
      if(lb2 <= thr){
        statScanEvals++;
        statScanVisits++;
        if((*budget)-- <= 0) return best <= thr ? best : -1;
        u8 epE[16];
        permEp16(epE, ep, candM[i]);
        int exLB = endpointExactLB(candCp[i], rankEp8(epE), candSpc[i]);
        if(exLB > lb2) lb2 = exLB;
      }
      if(1 + lb2 < best) best = 1 + lb2;
      if(best <= thr - cfgScanExit) return best;
    }
    return best;
  }
  const u8 *tsRow = cfgEnumRow ? &tsMovePrun[(ct * 495 + cs) * 18] : 0;
  const u8 *fsRow = cfgEnumRow ? &fsMovePrun[(cf * 495 + cs) * 18] : 0;
  const u16 *cm = &cornerMove[ccp * 18];
  const u16 *u1m = &urtoulMove[cu1 * 18];
  const u16 *u2m = &ubtodfMove[cu2 * 18];
  int candM[18], candB[18], candCp[18], candU1[18], candU2[18], candT[18], candF[18], candS[18], nc = 0;
  for(int k = 0; k < nn; k++){
    int m = next[k];
    int nt = twistMove[ct * 18 + m], nf = flipMove[cf * 18 + m], ns = sliceMove[cs * 18 + m];
    if(tsRow){
      int b = tsRow[m];
      if(b > rem - 1) continue;
      int b2 = fsRow[m]; if(b2 > b) b = b2;
      if(b > rem - 1) continue;
      if(flipTwist[nt * 2048 + nf] > rem - 1) continue;
    } else if(dist1GtPair(nt, nf, ns, rem - 1)) continue;
    int ncp = cm[m], nu1 = u1m[m], nu2 = u2m[m];
    int cb = ballBestFromC[rem - 1][ncp];
    int ce = ballBestFromE[rem - 1][nu1]; if(ce > cb) cb = ce;
    int ce2 = ballBestFromE2[rem - 1][nu2]; if(ce2 > cb) cb = ce2;
    if(cb + 1 > thr) continue;
    candM[nc] = m; candB[nc] = cb; candCp[nc] = ncp; candU1[nc] = nu1; candU2[nc] = nu2;
    candT[nc] = nt; candF[nc] = nf; candS[nc] = ns; nc++;
  }
  for(int i = 1; i < nc; i++){
    int lm = candM[i], lb = candB[i], lc = candCp[i], l1 = candU1[i], l2 = candU2[i], lt = candT[i], lf = candF[i], ls = candS[i], j = i - 1;
    while(j >= 0 && candB[j] > lb){
      candM[j + 1] = candM[j]; candB[j + 1] = candB[j]; candCp[j + 1] = candCp[j]; candU1[j + 1] = candU1[j]; candU2[j + 1] = candU2[j];
      candT[j + 1] = candT[j]; candF[j + 1] = candF[j]; candS[j + 1] = candS[j]; j--;
    }
    candM[j + 1] = lm; candB[j + 1] = lb; candCp[j + 1] = lc; candU1[j + 1] = l1; candU2[j + 1] = l2;
    candT[j + 1] = lt; candF[j + 1] = lf; candS[j + 1] = ls;
  }
  for(int i = 0; i < nc; i++){
    statScanVisits++;
    if((*budget)-- <= 0) return best <= thr ? best : -1;
    if(candB[i] + 1 >= best) break;
    u8 epN[16];
    permEp16(epN, ep, candM[i]);
    int sub = scanExactRec(candT[i], candF[i], candS[i], candCp[i], candU1[i], candU2[i], epN, candM[i] / 3, rem - 1, thr - 1, budget);
    if(sub < 0) return best <= thr ? best : -1;
    if(sub + 1 < best) best = sub + 1;
    if(best <= thr - cfgScanExit) return best;
  }
  return best;
}
static void enumGenChildren(Dir *dir, int d){
  int L1 = dir->enumL1;
  int eb = effBest();
  int rem1 = L1 - d - 1;
  int twist = dir->sTwist[d], flip = dir->sFlip[d], slice = dir->sSlice[d], cp = dir->sCp[d];
  int b = d * 18;
  const u16 *tm = &twistMove[twist * 18], *fm = &flipMove[flip * 18], *sm = &sliceMove[slice * 18], *cm = &cornerMove[cp * 18];
  const u16 *u1m = &urtoulMove[dir->sU1[d] * 18], *u2m = &ubtodfMove[dir->sU2[d] * 18];
  const u8 *lbRow = lvlBound[rem1];
  const u8 *next = NEXT1[dir->sLast[d]];
  int nn = NEXT1N[dir->sLast[d]];
  int cap2 = eb - L1 - 1;
  const u32 *tpRow = cfgEnumPack ? &tsPack[(twist * 495 + slice) * 18] : 0;
  const u16 *fpRow = cfgEnumPack ? &fsPack[(flip * 495 + slice) * 18] : 0;
  const u8 *tsRow = cfgEnumRow ? &tsMovePrun[(twist * 495 + slice) * 18] : 0;
  const u8 *fsRow = cfgEnumRow ? &fsMovePrun[(flip * 495 + slice) * 18] : 0;
  u32 seedD = (dir->seedBase ^ (u32)L1 * 40503u) ^ (u32)(d * 0x27D4EB2Fu);
  int scores[18];
  int cnt = 0;
  int useTF = cfgEnumAbs && cfgUseAbs && absTF && rem1 >= cfgEnumAbsRem;
  // Two-pass child generation in exact mode: first resolve every child's
  // coordinates, pair bound and canonical orbit id (all cache-hot loads),
  // then issue the scattered exact-distance loads back to back so their
  // latencies overlap instead of serialising behind each child's canon work.
  int preId[18], preCt[18], preCf[18], preCs[18], preD1[18];
  if(exactDist){
    for(int k = 0; k < nn; k++){
      int m = next[k];
      int ct, cf, cs, d1c, v;
      if(cfgEnumRow){
        d1c = tsRow[m];
        if(d1c > rem1){ preId[k] = -1; continue; }
        v = fsRow[m]; if(v > d1c) d1c = v;
        if(d1c > rem1){ preId[k] = -1; continue; }
        ct = tm[m]; cf = fm[m]; cs = sm[m];
      } else {
        ct = tm[m]; cf = fm[m]; cs = sm[m];
        d1c = twistSlice[ct * 495 + cs];
        if(d1c > rem1){ preId[k] = -1; continue; }
        v = flipSlice[cf * 495 + cs]; if(v > d1c) d1c = v;
        if(d1c > rem1){ preId[k] = -1; continue; }
      }
      preCt[k] = ct; preCf[k] = cf; preCs[k] = cs; preD1[k] = d1c;
      preId[k] = (cfgExactSkip == 0 || d1c > rem1 - cfgExactSkip) ? exactOrbitId(ct, cf, cs) : -2;
    }
  }
  for(int k = 0; k < nn; k++){
    int m = next[k];
    int ct, cf, cs, d1c, v;
    int tfv = -1;
    if(exactDist){
      int pid = preId[k];
      if(pid == -1) continue;
      ct = preCt[k]; cf = preCf[k]; cs = preCs[k]; d1c = preD1[k];
      if(pid >= 0){
        int dv = (exactDist[pid >> 1] >> ((pid & 1) << 2)) & 15;
        d1c = dv == 15 ? cfgExactDepth + 1 : dv;
        if(d1c > rem1) continue;
      }
    } else if(useTF){
      tfv = tfDist(tm[m], fm[m], sm[m]);
      if(tfv > rem1) continue;
    }
    if(exactDist){
    } else if(cfgEnumRow){
      d1c = tsRow[m];
      if(d1c > rem1) continue;
      v = fsRow[m]; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
      ct = tm[m]; cf = fm[m]; cs = sm[m];
    } else if(cfgEnumPack){
      u32 tp = tpRow[m];
      d1c = (tp >> 21) & 31;
      if(d1c > rem1) continue;
      u16 fp = fpRow[m];
      v = (fp >> 11) & 31; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
      ct = tp & 4095; cs = (tp >> 12) & 511; cf = fp & 2047;
    } else {
      ct = tm[m]; cs = sm[m];
      d1c = twistSlice[ct * 495 + cs];
      if(d1c > rem1) continue;
      cf = fm[m];
      v = flipSlice[cf * 495 + cs]; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
    }
    if(tfv > d1c) d1c = tfv;
    if(!exactDist && cfgEnumAbs && cfgUseAbs && rem1 >= cfgEnumAbsRem){
      if(absTF && tfv < 0){ int a1 = tfDist(ct, cf, cs); if(a1 > d1c) d1c = a1; if(d1c > rem1) continue; }
      if(absTS){ int a2 = absTS[(ct * 495 + cs) * absKF + dFlip[cf]]; if(a2 > d1c) d1c = a2; if(d1c > rem1) continue; }
      if(absFS){ int a3 = absFS[(cf * 495 + cs) * absKT + dTwist[ct]]; if(a3 > d1c) d1c = a3; if(d1c > rem1) continue; }
    }
    if(!exactDist && (cfgEnumFT == 1 || (cfgEnumFT == 2 && rem1 <= 4))){
      v = flipTwist[ct * 2048 + cf]; if(v > d1c) d1c = v;
      if(d1c > rem1) continue;
    }
    int ccp = cm[m];
    int lb = lbRow[ccp];
    if(L1 + lb >= eb) continue;
    int cu1 = 0, cu2 = 0;
    if(cfgEnumCU && cuBound1){
      cu1 = u1m[m]; cu2 = u2m[m];
      if(d + 1 + cuBound1[ccp * 1320 + cu1] >= eb) continue;
      if(d + 1 + cuBound2[ccp * 1320 + cu2] >= eb) continue;
    }
    int cEpcV = -1, cSpcV = -1;
    int noiseV = cfgEnumNoise ? (noiseTab[(ct * 31 + cf * 17 + cs * 7 + ccp + (seedD >> 4)) & 4095] & cfgEnumNoise) : 0;
    int score = lb * 8 + d1c + noiseV;
    int useExact = cfgEnumExact >= 1 && cap2 <= 7;
    if(rem1 == 0){
      if(IN2[m]) continue;
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      cEpcV = rankEp8(epC); cSpcV = rankSp4(epC);
      int lb2 = cornerSlice[ccp * 24 + cSpcV];
      int lb2e = edgeSlice[cEpcV * 24 + cSpcV]; if(lb2e > lb2) lb2 = lb2e;
      if(useExact && lb2 <= cap2 + 1){
        int exLB = endpointExactLB(ccp, cEpcV, cSpcV);
        if(exLB > lb2) lb2 = exLB;
        if(lb2 > cap2) continue;
      } else if(lb2 > cap2) continue;
      int tb = dir->prefixLen + L1 + lb2 - (dir->prefixLen ? 2 : 0);
      if(tb < dir->minBound) dir->minBound = tb;
      if(dir->parent && tb < dir->parent->minBound) dir->parent->minBound = tb;
      score = lb2 * 8 + lb + noiseV;
    } else if(rem1 == 1 && cfgEnumPenult){
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      int minLb2 = 99;
      if(ct == 0 && cf == 0 && cs == 0){
        int gspc = rankSp4(epC);
        int lb2 = cornerSlice[ccp * 24 + gspc];
        if(lb2 <= cap2 + 1){
          int gepc = rankEp8(epC);
          int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
          if(useExact && lb2 <= cap2 + 1){
            int exLB = endpointExactLB(ccp, gepc, gspc);
            if(exLB > lb2) lb2 = exLB;
          }
        }
        if(lb2 > cap2 + 1) continue;
        score = lb2 * 8 + lb + noiseV;
      } else {
      const u8 *next2 = NEXT1[m / 3];
      int nn2 = NEXT1N[m / 3];
      for(int k2 = 0; k2 < nn2; k2++){
        int m2 = next2[k2];
        if(IN2[m2]) continue;
        if(twistMove[ct * 18 + m2] || flipMove[cf * 18 + m2] || sliceMove[cs * 18 + m2]) continue;
        int gcp = cornerMove[ccp * 18 + m2];
        u8 epG[16];
        permEp16(epG, epC, m2);
        int gspc = rankSp4(epG);
        int lb2 = cornerSlice[gcp * 24 + gspc];
        if(lb2 <= cap2 + 1){
          int gepc = rankEp8(epG);
          int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
          if(useExact && lb2 <= cap2 + 1){
            int exLB = endpointExactLB(gcp, gepc, gspc);
            if(exLB > lb2) lb2 = exLB;
          }
        }
        if(lb2 < minLb2) minLb2 = lb2;
        if(minLb2 <= cap2) break;
      }
      if(minLb2 > cap2) continue;
      if(cfgEnumPenultOrder) score = minLb2 * 8 + lb + noiseV;
      }
    } else if(rem1 == 2 && cfgEnumExact >= 2 && cap2 <= 7){
      statGpScans++;
      // Grandparent scan: keep this child only when some endpoint two moves
      // below has an exact phase-2 bound within the cap. The scan exits on
      // the first surviving endpoint; subtrees whose endpoints all miss the
      // MITM table (exact phase 2 above its depth) are pruned whole.
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      int minLb2 = 99;
      if(ct == 0 && cf == 0 && cs == 0){
        // The child itself is a G1 endpoint: it improves the incumbent iff
        // its phase-2 bound fits the remaining total budget.
        int gspc = rankSp4(epC);
        int lb2 = cornerSlice[ccp * 24 + gspc];
        if(lb2 <= cap2 + 2){
          int gepc = rankEp8(epC);
          int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
          if(lb2 <= cap2 + 2){
            int exLB = endpointExactLB(ccp, gepc, gspc);
            if(exLB > lb2) lb2 = exLB;
          }
        }
        if(lb2 > cap2 + 2) continue;
        score = lb2 * 8 + lb + noiseV;
      } else {
      const u8 *next2 = NEXT1[m / 3];
      int nn2 = NEXT1N[m / 3];
      for(int k2 = 0; k2 < nn2 && minLb2 > cap2; k2++){
        int m2 = next2[k2];
        int ct2 = twistMove[ct * 18 + m2], cf2 = flipMove[cf * 18 + m2], cs2 = sliceMove[cs * 18 + m2];
        if(dist1GtPair(ct2, cf2, cs2, 1)) continue;
        int ccp2 = cornerMove[ccp * 18 + m2];
        u8 epG[16];
        permEp16(epG, epC, m2);
        if(ct2 == 0 && cf2 == 0 && cs2 == 0){
          // Endpoint one move below the child (depth L1-1): it improves the
          // incumbent iff 1 + lb2 <= cap2 + 2.
          int gspc = rankSp4(epG);
          int lb2 = cornerSlice[ccp2 * 24 + gspc];
          if(lb2 <= cap2 + 1){
            int gepc = rankEp8(epG);
            int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
            if(lb2 <= cap2 + 1){
              int exLB = endpointExactLB(ccp2, gepc, gspc);
              if(exLB > lb2) lb2 = exLB;
            }
          }
          if(lb2 - 1 < minLb2) minLb2 = lb2 - 1;
          if(minLb2 <= cap2) break;
          continue;
        }
        const u8 *next3 = NEXT1[m2 / 3];
        int nn3 = NEXT1N[m2 / 3];
        for(int k3 = 0; k3 < nn3; k3++){
          int m3 = next3[k3];
          if(IN2[m3]) continue;
          if(twistMove[ct2 * 18 + m3] || flipMove[cf2 * 18 + m3] || sliceMove[cs2 * 18 + m3]) continue;
          int gcp = cornerMove[ccp2 * 18 + m3];
          u8 epE[16];
          permEp16(epE, epG, m3);
          int gspc = rankSp4(epE);
          int lb2 = cornerSlice[gcp * 24 + gspc];
          if(lb2 > cap2 + 1) continue;
          int gepc = rankEp8(epE);
          int lb2e = edgeSlice[gepc * 24 + gspc]; if(lb2e > lb2) lb2 = lb2e;
          if(lb2 > cap2 + 1) continue;
          statGpEvals++;
          int exLB = endpointExactLB(gcp, gepc, gspc);
          if(exLB > lb2) lb2 = exLB;
          if(lb2 < minLb2) minLb2 = lb2;
          if(minLb2 <= cap2) break;
        }
      }
      if(minLb2 > cap2) continue;
      score = minLb2 * 8 + lb + noiseV;
      }
    } else if(rem1 >= 3 && rem1 <= cfgEnumExactDepth && cap2 <= 7 && lb >= cap2 - cfgScanGate){
      // Deeper exact ordering: scan the endpoints rem1 moves below this child
      // and order by their minimum strengthened phase-2 bound, so the dive
      // reaches low phase-2 endpoints early in a partial L14/L15 drive. The
      // scan is budget-capped; an exhausted scan never prunes.
      u8 epC[16];
      permEp16(epC, &dir->epSt[d * 12], m);
      int budget = cfgScanBudget;
      statScanCalls++;
      int minLb2 = scanExactRec(ct, cf, cs, ccp, u1m[m], u2m[m], epC, m / 3, rem1, cap2 + rem1, &budget);
      if(minLb2 > cap2 + rem1) continue;
      score = (minLb2 < 0 ? cap2 + rem1 : minLb2) * 8 + lb + noiseV;
    }
    int j = b + cnt;
    dir->cMv[j] = m; dir->cTw[j] = ct; dir->cFl[j] = cf; dir->cSl[j] = cs; dir->cCp[j] = ccp;
    dir->cU1[j] = cu1; dir->cU2[j] = cu2; dir->cLb[j] = lb;
    dir->cEpc[j] = cEpcV; dir->cSpc[j] = cSpcV;
    scores[cnt] = score;
    cnt++;
  }
  dir->sCnt[d] = cnt;
  if(cfgEnumOrder){
    int ord[18];
    for(int i = 0; i < cnt; i++) ord[i] = i;
    for(int i = 1; i < cnt; i++){
      int v2 = ord[i], sv = scores[v2], j = i - 1;
      while(j >= 0 && scores[ord[j]] > sv){ ord[j + 1] = ord[j]; j--; }
      ord[j + 1] = v2;
    }
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = ord[i];
  } else {
    for(int i = 0; i < cnt; i++) dir->cOrd[b + i] = i;
  }
  dir->eIdx[d] = 0;
}
static void runEnumSlice(Dir *dir){
  int L1 = dir->enumL1;
  while(dir->eSp > 0){
    int d = dir->eSp - 1;
    if(dir->eIdx[d] == -1){
      if(nodeClock >= sliceEnd){ sliceAbort = 1; return; }
      nodeClock++;
      statP1++;
      dir->p1Nodes++;
      dir->lvlNodes[L1]++;
      int rem = L1 - d;
      if(rem == 0){
        dir->lvlEp[L1]++;
        handleEndpoint(dir, d);
        dir->eSp--;
        if(sliceAbort) return;
        continue;
      }
      if(L1 + dir->sLb[d] >= effBest()){ dir->eSp--; continue; }
      if(!exactDist && cfgEnumFT != 1 && cfgEnumFT != 3 && flipTwist[dir->sTwist[d] * 2048 + dir->sFlip[d]] > rem){ dir->eSp--; continue; }
      if(cfgEnumAbsEntry && cfgUseAbs){
        int tw = dir->sTwist[d], fl = dir->sFlip[d], sl = dir->sSlice[d];
        int ad = 0;
        if(absTF){ int a1 = tfDist(tw, fl, sl); if(a1 > ad) ad = a1; }
        if(ad <= rem && absTS){ int a2 = absTS[(tw * 495 + sl) * absKF + dFlip[fl]]; if(a2 > ad) ad = a2; }
        if(ad <= rem && absFS){ int a3 = absFS[(fl * 495 + sl) * absKT + dTwist[tw]]; if(a3 > ad) ad = a3; }
        if(ad > rem){ dir->eSp--; continue; }
      }
      enumGenChildren(dir, d);
      if(dir->sCnt[d] == 0) dir->eSp--;
      continue;
    }
    if(dir->eIdx[d] < dir->sCnt[d]){
      int b = d * 18;
      int k = dir->cOrd[b + dir->eIdx[d]++];
      int nd = d + 1;
      dir->path[d] = dir->cMv[b + k];
      dir->sTwist[nd] = dir->cTw[b + k]; dir->sFlip[nd] = dir->cFl[b + k]; dir->sSlice[nd] = dir->cSl[b + k];
      dir->sCp[nd] = dir->cCp[b + k]; dir->sU1[nd] = dir->cU1[b + k]; dir->sU2[nd] = dir->cU2[b + k];
      dir->sLb[nd] = dir->cLb[b + k];
      dir->sEpc[nd] = dir->cEpc[b + k]; dir->sSpc[nd] = dir->cSpc[b + k];
      {
        const u8 *q = moveEp[dir->cMv[b + k]];
        for(int i = 0; i < 12; i++) dir->epSt[nd * 12 + i] = dir->epSt[d * 12 + q[i]];
      }
      dir->sLast[nd] = dir->cMv[b + k] / 3;
      dir->eIdx[nd] = -1;
      dir->eSp++;
      continue;
    }
    dir->eSp--;
  }
  dir->enumActive = 0;
  dir->levelDone[L1] = 1;
}

// ---- cube parsing and slot setup ----
static void parseCubie(const u8 *s, u8 *cp, u8 *co, u8 *ep, u8 *eo){
  for(int i = 0; i < 8; i++){
    int ori = 0;
    while(s[CFACE[i][ori]] != 'U' && s[CFACE[i][ori]] != 'D') ori++;
    char name[4];
    name[0] = s[CFACE[i][ori]]; name[1] = s[CFACE[i][(ori + 1) % 3]]; name[2] = s[CFACE[i][(ori + 2) % 3]]; name[3] = 0;
    for(int c = 0; c < 8; c++) if(name[0] == CCN[c][0] && name[1] == CCN[c][1] && name[2] == CCN[c][2]) cp[i] = c;
    co[i] = ori;
  }
  for(int i = 0; i < 12; i++){
    char a = s[EFACE[i][0]], b = s[EFACE[i][1]];
    int found = -1;
    for(int c = 0; c < 12; c++) if(a == ECN[c][0] && b == ECN[c][1]) found = c;
    if(found >= 0){ ep[i] = found; eo[i] = 0; }
    else {
      for(int c = 0; c < 12; c++) if(b == ECN[c][0] && a == ECN[c][1]) found = c;
      ep[i] = found; eo[i] = 1;
    }
  }
}
static void invertCubie(const u8 *cp, const u8 *co, const u8 *ep, const u8 *eo, u8 *icp, u8 *ico, u8 *iep, u8 *ieo){
  for(int i = 0; i < 8; i++) icp[cp[i]] = i;
  for(int i = 0; i < 8; i++) ico[i] = (3 - co[icp[i]]) % 3;
  for(int i = 0; i < 12; i++) iep[ep[i]] = i;
  for(int i = 0; i < 12; i++) ieo[i] = eo[iep[i]];
}
// Root lower bound on the total solution length of a cube from its phase-1 coordinates:
// the max of dist1, the corner distance, the edge-triple relaxations, and the ball bound.
static int lbRootOf(int twist, int flip, int slice, int cp, int u1, int u2){
  int d1 = dist1Of(twist, flip, slice);
  int b = d1;
  int cd = cornerDistAll[cp]; if(cd > b) b = cd;
  int fe = fE[u1 * 1320 + u2]; if(fe > b) b = fe;
  int g2 = pdbSU1[slice * 1320 + u1]; if(g2 > b) b = g2;
  int g3 = pdbSU2[slice * 1320 + u2]; if(g3 > b) b = g3;
  int kk = d1 > 16 ? 16 : d1;
  int ballBest = ballBestFromC[kk][cp];
  if(cfgUseJB & 1){
    int bTU = 250, bFU = 250;
    for(int k = kk; k <= 16; k++){
      int v1 = k + ballTU[k][twist * 1320 + u1]; if(v1 < bTU) bTU = v1;
      int v2 = k + ballFU[k][flip * 1320 + u2]; if(v2 < bFU) bFU = v2;
    }
    if(bTU < ballBest) ballBest = bTU;
    if(bFU < ballBest) ballBest = bFU;
  } else {
    int ve = ballBestFromE[kk][u1]; if(ve < ballBest) ballBest = ve;
    int ve2 = ballBestFromE2[kk][u2]; if(ve2 < ballBest) ballBest = ve2;
  }
  if(cfgUseJB & 2){
    int bS1 = 250, bS2 = 250;
    for(int k = kk; k <= 16; k++){
      int v1 = k + ballSU1[k][slice * 1320 + u1]; if(v1 < bS1) bS1 = v1;
      int v2 = k + ballSU2[k][slice * 1320 + u2]; if(v2 < bS2) bS2 = v2;
    }
    if(bS1 < ballBest) ballBest = bS1;
    if(bS2 < ballBest) ballBest = bS2;
  }
  if(fe < ballBest) ballBest = fe;
  if(ballBest > b) b = ballBest;
  if(cfgUseCU){
    int c1 = cuBound1[cp * 1320 + u1]; if(c1 > b) b = c1;
    int c2 = cuBound2[cp * 1320 + u2]; if(c2 > b) b = c2;
  }
  return b;
}
static void setupDirCommon(Dir *dir, const u8 *cp, const u8 *co, const u8 *ep, const u8 *eo, int inv){
  dir->inv = inv;
  dir->twist0 = twistGet(co); dir->flip0 = flipGet(eo); dir->slice0 = sliceGet(ep);
  dir->cp0 = rankPerm(cp, 8);
  dir->u10 = edge3Get(ep, 0); dir->u20 = edge3Get(ep, 3);
  dir->eA0 = edgeSubGet(ep, eo, 0); dir->eB0 = edgeSubGet(ep, eo, 6);
  for(int i = 0; i < 12; i++){ dir->ep0[i] = ep[i]; dir->eo0[i] = eo[i]; }
  dir->d1min = dist1Of(dir->twist0, dir->flip0, dir->slice0);
  dir->pdbH0 = 0;
  dir->lbRoot = lbRootOf(dir->twist0, dir->flip0, dir->slice0, dir->cp0, dir->u10, dir->u20);
  dir->seedBase = ((u32)dir->twist0 * 2654435761u) ^ ((u32)dir->flip0 * 40503u) ^ ((u32)dir->slice0 * 2246822519u) ^ ((u32)dir->cp0 * 3266489917u) ^ (inv ? 0x9E3779B9u : 0x85EBCA6Bu);
  dir->seedNow = dir->seedBase;
  dir->passSeed = 0; dir->passNextL1 = dir->d1min; dir->ranThisPass = 0;
  dir->curL1 = 0; dir->sp = 0; dir->levelActive = 0; dir->levelUnresolved = 0; dir->levelP1Start = 0; dir->p1Nodes = 0;
  dir->passCompleted = 0;
  for(int L = 0; L < 17; L++){ dir->levelDone[L] = 0; dir->lvlNodes[L] = 0; dir->lvlEp[L] = 0; }
  dir->retryN = 0;
  dir->proven = 0; dir->stalledBest = -1; dir->bestFound = 99; dir->minBound = 99;
  dir->nodes = 0; dir->endpoints = 0;
  dir->lastImpPrefix = 0; dir->lastImpL1 = 0;
}
static void setupDir(Dir *dir, const u8 *cp, const u8 *co, const u8 *ep, const u8 *eo, int inv){
  dir->memo = &dir->memoStorage;
  if(dir->memo->ready) memoReset(dir->memo);
  setupDirCommon(dir, cp, co, ep, eo, inv);
  dir->parent = 0;
  dir->prefixLen = 0;
  dir->deepN = 0; dir->deepDone = 0; dir->pmDone = 0;
  dir->pmCand = 0; dir->pmQuick = 0; dir->pmQuickImp = 0; dir->pmQuickFound = 0; dir->pmBestQt = 99; dir->pmNodes = 0;
}
// Sets up a premove search on the cube reached by applying prefix to the parent cube.
// The search shares the parent endpoint memo; queued retry flags of a reused scratch dir
// are cleared first so the shared memo never points at a discarded retry list.
static void setupPremoveDir(Dir *dir, Dir *parent, const u8 *cp, const u8 *co, const u8 *ep, const u8 *eo, const u8 *prefix, int prefixLen, int fresh){
  if(!fresh && dir->memo && dir->memo->ready){
    for(int i = 0; i < dir->retryN; i++){
      Retry *e = &dir->retries[i];
      int s = memoSlot(dir->memo, (u32)e->cp * 40320 + e->ep, e->sp * 7 + e->last, 0);
      if(s >= 0) dir->memo->queued[s] = -1;
    }
  }
  if(fresh){ dir->retries = 0; dir->retryCap = 0; dir->memoStorage.ready = 0; }
  dir->memo = parent->memo;
  setupDirCommon(dir, cp, co, ep, eo, parent->inv);
  dir->parent = parent;
  dir->prefixLen = prefixLen;
  u32 ph = 0;
  for(int i = 0; i < 4; i++){ dir->prefix[i] = i < prefixLen ? prefix[i] : 0; ph = ph * 31u + dir->prefix[i] + 1u; }
  dir->seedBase ^= ph * 2654435761u ^ parent->seedBase;
  dir->seedNow = dir->seedBase;
  dir->deepN = 0; dir->deepDone = 0; dir->pmDone = 0;
  dir->pmCand = 0; dir->pmQuick = 0; dir->pmQuickImp = 0; dir->pmQuickFound = 0; dir->pmBestQt = 99; dir->pmNodes = 0;
}
static void dirCubie(Dir *dir, u8 *cp, u8 *co, u8 *ep, u8 *eo){
  unrankPerm(dir->cp0, 8, cp, 0);
  int x = dir->twist0, s = 0;
  for(int i = 6; i >= 0; i--){ co[i] = x % 3; s += co[i]; x /= 3; }
  co[7] = (3 - (s % 3)) % 3;
  for(int i = 0; i < 12; i++){ ep[i] = dir->ep0[i]; eo[i] = dir->eo0[i]; }
}
static void applyMoveCubie(u8 *cp, u8 *co, u8 *ep, u8 *eo, int m){
  int f = m / 3, p = m % 3;
  for(int t = 0; t <= p; t++){
    u8 ncp[8], nco[8], nep[12], neo[12];
    for(int i = 0; i < 8; i++){ ncp[i] = cp[BCP[f][i]]; nco[i] = (co[BCP[f][i]] + BCO[f][i]) % 3; }
    for(int i = 0; i < 12; i++){ nep[i] = ep[BEP[f][i]]; neo[i] = (eo[BEP[f][i]] + BEO[f][i]) & 1; }
    for(int i = 0; i < 8; i++){ cp[i] = ncp[i]; co[i] = nco[i]; }
    for(int i = 0; i < 12; i++){ ep[i] = nep[i]; eo[i] = neo[i]; }
  }
}

// ---- premove sampling ----
// Canonical prefixes (NEXT1 order: no same face twice, opposite faces in canonical order)
// of length 1..cfgPmMax. Length-4 prefixes are pooled and only the 500 with the smallest
// key (prefix length + premoved root bound) are kept; the merged list is counting-sorted
// by key, stable in generation order, so the order is deterministic.
typedef struct { u32 pack; u8 len; u8 key; u8 d1; } PmCand;
static PmCand pmCands[8192];
static int pmCandN = 0;
static u32 pm4Pack[60000];
static u8 pm4Key[60000];
static u8 pm4D1[60000];
static int pm4N = 0;
static void genPmRec(u8 *cp, u8 *co, u8 *ep, u8 *eo, int depth, int lastFace, u32 pack){
  if(depth >= 1){
    int twist = twistGet(co), flip = flipGet(eo), slice = sliceGet(ep);
    int lb = lbRootOf(twist, flip, slice, rankPerm(cp, 8), edge3Get(ep, 0), edge3Get(ep, 3));
    int key = depth + lb;
    if(key > 250) key = 250;
    int d1part = depth + dist1Of(twist, flip, slice);
    if(depth <= 3){
      if(pmCandN < 8192){ pmCands[pmCandN].pack = pack; pmCands[pmCandN].len = (u8)depth; pmCands[pmCandN].key = (u8)key; pmCands[pmCandN].d1 = (u8)d1part; pmCandN++; }
    } else if(pm4N < 60000){
      pm4Pack[pm4N] = pack; pm4Key[pm4N] = (u8)key; pm4D1[pm4N] = (u8)d1part; pm4N++;
    }
  }
  if(depth >= cfgPmMax) return;
  const u8 *next = NEXT1[lastFace];
  int nn = NEXT1N[lastFace];
  for(int k = 0; k < nn; k++){
    int m = next[k];
    u8 scp[8], sco[8], sep[12], seo[12];
    for(int i = 0; i < 8; i++){ scp[i] = cp[i]; sco[i] = co[i]; }
    for(int i = 0; i < 12; i++){ sep[i] = ep[i]; seo[i] = eo[i]; }
    applyMoveCubie(cp, co, ep, eo, m);
    genPmRec(cp, co, ep, eo, depth + 1, m / 3, pack | ((u32)m << (5 * depth)));
    for(int i = 0; i < 8; i++){ cp[i] = scp[i]; co[i] = sco[i]; }
    for(int i = 0; i < 12; i++){ ep[i] = sep[i]; eo[i] = seo[i]; }
  }
}
static void genCandidates(Dir *dir){
  u8 cp[8], co[8], ep[12], eo[12];
  dirCubie(dir, cp, co, ep, eo);
  pmCandN = 0; pm4N = 0;
  genPmRec(cp, co, ep, eo, 0, 6, 0);
  if(pm4N > 0){
    // Keep the 500 length-4 prefixes with the smallest (key, phase-1 part): counting
    // sort by phase-1 part then by key, both stable, then take the head.
    static u32 sPack[60000];
    static u8 sKey[60000], sD1[60000];
    int cnt[256];
    for(int i = 0; i < 256; i++) cnt[i] = 0;
    for(int i = 0; i < pm4N; i++) cnt[pm4D1[i]]++;
    int pos = 0;
    for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
    for(int i = 0; i < pm4N; i++){ int j = cnt[pm4D1[i]]++; sPack[j] = pm4Pack[i]; sKey[j] = pm4Key[i]; sD1[j] = pm4D1[i]; }
    for(int i = 0; i < 256; i++) cnt[i] = 0;
    for(int i = 0; i < pm4N; i++) cnt[sKey[i]]++;
    pos = 0;
    for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
    for(int i = 0; i < pm4N; i++){ int j = cnt[sKey[i]]++; pm4Pack[j] = sPack[i]; pm4Key[j] = sKey[i]; pm4D1[j] = sD1[i]; }
    int take = pm4N < 500 ? pm4N : 500;
    for(int i = 0; i < take; i++){
      if(pmCandN < 8192){ pmCands[pmCandN].pack = pm4Pack[i]; pmCands[pmCandN].len = 4; pmCands[pmCandN].key = pm4Key[i]; pmCands[pmCandN].d1 = pm4D1[i]; pmCandN++; }
    }
  }
  // Counting sort candidates by (key, phase-1 part), stable in generation order.
  static PmCand sorted[8192];
  int cnt[256];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < pmCandN; i++) cnt[pmCands[i].d1]++;
  int pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < pmCandN; i++) sorted[cnt[pmCands[i].d1]++] = pmCands[i];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < pmCandN; i++) cnt[sorted[i].key]++;
  pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < pmCandN; i++) pmCands[cnt[sorted[i].key]++] = sorted[i];
}
// Quick-solve one premove: dive the shortest phase-1 levels of the premoved cube under a
// small node cap. The level dive's endpoint lookahead steers it to low-bound endpoints;
// a variable-length total dive was measured worse (no exact endpoint steering). Returns
// the best total found (99 when the dive found nothing) and reports the dive's smallest
// endpoint bound and endpoint count through gQuickTb/gQuickEp: deep-prefix selection
// ranks by those, since low-bound endpoints cluster under the prefixes whose quick dive
// already brushed against them.
static int gQuickTb = 99, gQuickEp = 0;
static int quickSolve(Dir *parent, const PmCand *cand, u64 nodeCap){
  u64 startClock = nodeClock;
  u8 cp[8], co[8], ep[12], eo[12];
  dirCubie(parent, cp, co, ep, eo);
  u8 prefix[4];
  for(int i = 0; i < cand->len; i++){ prefix[i] = (u8)((cand->pack >> (5 * i)) & 31); applyMoveCubie(cp, co, ep, eo, prefix[i]); }
  Dir *dir = &scratchDir;
  setupPremoveDir(dir, parent, cp, co, ep, eo, prefix, cand->len, 0);
  curDir = dir;
  recPrefix = dir->prefix; recPrefixLen = dir->prefixLen;
  sliceEnd = nodeClock + nodeCap;
  sliceAbort = 0;
  int savedSub = p2Subcap;
  p2Subcap = 4000;
  for(int L1 = dir->d1min; L1 <= dir->d1min + 3 && L1 <= 16 && nodeClock < sliceEnd; L1++){
    if(!levelNeeded(dir, L1)) continue;
    startLevel(dir, L1);
    runLevelSlice(dir);
    if(sliceAbort) break;
  }
  p2Subcap = savedSub;
  dir->sp = 0; dir->levelActive = 0; sliceAbort = 0;
  parent->pmNodes += nodeClock - startClock;
  gQuickTb = dir->minBound;
  gQuickEp = dir->endpoints;
  return dir->bestFound;
}

// ---- exports ----
__attribute__((export_name("initTables"))) int initTables(void){ buildMoveTables(); return 0; }
__attribute__((export_name("initPruning"))) int initPruning(void){ buildPruning(); return 0; }
__attribute__((export_name("initCornerPDB"))) int initCornerPDB(void){ if(cfgUsePDB) buildCornerPDB(); return 0; }
__attribute__((export_name("initEdgePDB"))) int initEdgePDB(void){ if(cfgUsePDB >= 2) buildEdgePDB(); return 0; }
__attribute__((export_name("initMitm"))) int initMitm(void){ buildMitm(); return mitmCount; }
__attribute__((export_name("inPtr"))) u8 *inPtr(void){ return inBuf; }
__attribute__((export_name("outPtr"))) u8 *outPtr(void){ return outBuf; }
__attribute__((export_name("setCube"))) int setCube(int slot){
  Slot *sl = &slots[slot];
  u8 cp[8], co[8], ep[12], eo[12], icp[8], ico[8], iep[12], ieo[12];
  parseCubie(inBuf, cp, co, ep, eo);
  invertCubie(cp, co, ep, eo, icp, ico, iep, ieo);
  setupDir(&sl->dirs[0], cp, co, ep, eo, 0);
  setupDir(&sl->dirs[1], icp, ico, iep, ieo, 1);
  sl->ready = 1; sl->proven = 0; sl->bestLenLocal = 99; sl->bestPrefixLen = 0; sl->bestL1 = 0; sl->nodes = 0; sl->endpoints = 0;
  int l0 = sl->dirs[0].lbRoot, l1 = sl->dirs[1].lbRoot;
  sl->lbMin = l0 < l1 ? l0 : l1;
  sl->lbMax = l0 > l1 ? l0 : l1;
  return sl->lbMax;
}
__attribute__((export_name("getLBMin"))) int getLBMin(int slot){ return slots[slot].lbMin; }
__attribute__((export_name("getLBMax"))) int getLBMax(int slot){ return slots[slot].lbMax; }
__attribute__((export_name("getBestLen"))) int getBestLen(int slot){ return slots[slot].bestLenLocal; }
__attribute__((export_name("isProven"))) int isProven(int slot){ return slots[slot].proven; }
__attribute__((export_name("statNodes"))) int statNodes(int slot){ return (int)slots[slot].nodes; }
__attribute__((export_name("statEndpoints"))) int statEndpoints(int slot){ return slots[slot].endpoints; }
__attribute__((export_name("statP1"))) int statP1Export(int slot){ (void)slot; return (int)statP1; }
__attribute__((export_name("statP2"))) int statP2Export(int slot){ (void)slot; return (int)statP2; }
__attribute__((export_name("levelStat"))) int levelStat(int slot, int di, int L1, int which){
  Dir *dir = &slots[slot].dirs[di];
  if(which == 0) return dir->levelDone[L1];
  if(which == 1) return (int)dir->lvlNodes[L1];
  return dir->lvlEp[L1];
}
__attribute__((export_name("setCfg"))) void setCfg(int idx, int v){
  switch(idx){
    case 0: cfgLevelCap = v; break;
    case 1: cfgNoiseAmp = v; break;
    case 2: cfgOrder = v; break;
    case 3: cfgP2Order = v; break;
    case 4: cfgPruneMode = v; break;
    case 5: cfgUseFT = v; break;
    case 6: cfgUseLvl = v; break;
    case 7: cfgP2Subcap = v; break;
    case 8: cfgMitmDepth = v; break;
    case 9: cfgEndpointOff = v; break;
    case 10: cfgUseEdge = v; break;
    case 11: cfgUseFE = v; break;
    case 12: cfgScoreMode = v; break;
    case 13: cfgUsePDB = v; break;
    case 14: cfgTotal = v; for(int s2 = 0; s2 < MAXSLOTS; s2++) for(int d2 = 0; d2 < 2; d2++){ slots[s2].dirs[d2].levelActive = 0; slots[s2].dirs[d2].passSeed = 0; } break;
    case 15: cfgLookahead = v; break;
    case 16: cfgPmMax = v; break;
    case 17: cfgPmQuickCap = v; break;
    case 18: cfgPmDeepN = v; break;
    case 19: cfgUseJB = v; break;
    case 20: cfgUseCU = v; break;
    case 21: cfgUseAbs = v; break;
    case 22: cfgEnumPenult = v; break;
    case 23: cfgEnumOrder = v; break;
    case 24: cfgEnumCU = v; break;
    case 25: cfgEnumFT = v; break;
    case 26: cfgEnumNoise = v; break;
    case 27: cfgEnumPenultOrder = v; break;
    case 28: cfgEnumAbs = v; break;
    case 29: cfgEnumPack = v; break;
    case 30: cfgEnumRow = v; break;
    case 31: cfgEnumAbsRem = v; break;
    case 32: cfgEnumExact = v; break;
    case 33: cfgEnumAbsMask = v; break;
    case 34: cfgEnumAbsEntry = v; break;
    case 35: cfgEnumExactDepth = v; break;
    case 36: cfgExact1 = v; break;
    case 37: cfgExactDepth = v; break;
    case 38: cfgScanBudget = v; break;
    case 39: cfgExactSkip = v; break;
    case 40: cfgScanGate = v; break;
    case 41: cfgScanExit = v; break;
  }
}
__attribute__((export_name("setOrderMode"))) void setOrderMode(int m){ cfgOrder = m; }
__attribute__((export_name("getDirLB"))) int getDirLB(int slot, int di){ return slots[slot].dirs[di].lbRoot; }
__attribute__((export_name("dirNodes"))) int dirNodes(int slot, int di){ return (int)slots[slot].dirs[di].nodes; }
__attribute__((export_name("dirProven"))) int dirProven(int slot, int di){ return slots[slot].dirs[di].proven; }
__attribute__((export_name("dirBestFound"))) int dirBestFound(int slot, int di){ return slots[slot].dirs[di].bestFound; }
__attribute__((export_name("dirMinBound"))) int dirMinBound(int slot, int di){ return slots[slot].dirs[di].minBound; }
__attribute__((export_name("statEpSeen"))) int statEpSeenE(int slot){ (void)slot; return (int)statEpSeen; }
__attribute__((export_name("statP2Calls"))) int statP2CallsE(int slot){ (void)slot; return (int)statP2Calls; }
__attribute__((export_name("statMitmLook"))) int statMitmLookE(int slot){ (void)slot; return (int)statMitmLook; }
__attribute__((export_name("statScanCalls"))) int statScanCallsE(int slot){ (void)slot; return (int)statScanCalls; }
__attribute__((export_name("statScanEvals"))) int statScanEvalsE(int slot){ (void)slot; return (int)statScanEvals; }
__attribute__((export_name("statGpScans"))) int statGpScansE(int slot){ (void)slot; return (int)statGpScans; }
__attribute__((export_name("statGpEvals"))) int statGpEvalsE(int slot){ (void)slot; return (int)statGpEvals; }
__attribute__((export_name("statScanVisits"))) int statScanVisitsE(int slot){ (void)slot; return (int)statScanVisits; }
__attribute__((export_name("statMitmHit"))) int statMitmHitE(int slot){ (void)slot; return (int)statMitmHit; }
__attribute__((export_name("statPasses"))) int statPassesE(int slot){ (void)slot; return (int)statPasses; }
__attribute__((export_name("getBestFound"))) int getBestFound(int slot){
  int a = slots[slot].dirs[0].bestFound, b = slots[slot].dirs[1].bestFound;
  return a < b ? a : b;
}
static int exportBest(Slot *sl, int bestLen){
  if(sl->bestLenLocal < bestLen){
    for(int i = 0; i < sl->bestLenLocal; i++) outBuf[i] = sl->bestMoves[i];
    return sl->bestLenLocal;
  }
  return -1;
}
// Runs one direction of a slot under a node budget, pruning against bestLen. Returns the
// slot's best length when this call improved it below bestLen, else -1.
__attribute__((export_name("solveDir"))) int solveDir(int slot, int di, int budget, int bestLen){
  Slot *sl = &slots[slot];
  curSlot = sl;
  bestLenRun = bestLen;
  runDir(&sl->dirs[di], (u64)budget);
  if(sl->dirs[0].proven && sl->dirs[1].proven) sl->proven = 1;
  return exportBest(sl, bestLen);
}
// Stage 8: lean exhaustive enumeration of one phase-1 length under a node budget.
// Resumable across calls; levelDone[L1] reports full enumeration. Returns the
// slot's best length when this call improved it below bestLen, else -1.
__attribute__((export_name("enumDir"))) int enumDir(int slot, int di, int L1, int budget, int bestLen){
  Slot *sl = &slots[slot];
  Dir *dir = &sl->dirs[di];
  curSlot = sl;
  curDir = dir;
  bestLenRun = bestLen;
  recPrefix = dir->prefix; recPrefixLen = dir->prefixLen;
  sliceEnd = nodeClock + (u64)budget;
  sliceAbort = 0;
  p2Subcap = cfgP2Subcap;
  u64 start = nodeClock;
  if(L1 < 0 || L1 > 16) return exportBest(sl, bestLen);
  if(!dir->levelDone[L1] && (L1 < dir->d1min || L1 >= effBest() || (L1 == 0 && (dir->twist0 | dir->flip0 | dir->slice0)))){
    dir->levelDone[L1] = 1;
    return exportBest(sl, bestLen);
  }
  processRetries(dir);
  if(!sliceAbort && !dir->levelDone[L1]){
    if(!dir->enumActive || dir->enumL1 != L1) enumStart(dir, L1);
    runEnumSlice(dir);
  }
  dir->nodes += nodeClock - start;
  curSlot->nodes += nodeClock - start;
  if(dir->lbRoot >= effBest()) dir->proven = 1;
  return exportBest(sl, bestLen);
}
// Premove phase of one direction: generate ranked prefix candidates, quick-solve them in
// key order until the node budget runs out, then keep the best cfgPmDeepN prefixes as
// resumable deep searches. Returns the slot's best length on improvement, else -1.
__attribute__((export_name("premoveQuick"))) int premoveQuick(int slot, int di, int budget, int bestLen){
  Slot *sl = &slots[slot];
  Dir *dir = &sl->dirs[di];
  curSlot = sl;
  bestLenRun = bestLen;
  if(dir->pmDone) return exportBest(sl, bestLen);
  int incumbent = bestLen;
  u64 end = nodeClock + (u64)budget;
  genCandidates(dir);
  dir->pmCand = pmCandN;
  typedef struct { u32 pack; u8 len; u8 key; u8 d1; u8 rankKey; u8 tb; u8 epB; } QRes;
  static QRes qres[8192];
  int qn = 0;
  for(int i = 0; i < pmCandN && nodeClock < end; i++){
    PmCand *cand = &pmCands[i];
    if(cand->key >= bestLenRun + 2) break;
    u64 cap = (u64)cfgPmQuickCap;
    if(nodeClock + cap > end) cap = end - nodeClock;
    int qt = quickSolve(dir, cand, cap);
    dir->pmQuick++;
    if(qt < incumbent) dir->pmQuickImp++;
    if(qt < 99){ dir->pmQuickFound++; if(qt < dir->pmBestQt) dir->pmBestQt = qt; }
    int rk = qt < 99 ? qt * 2 : 200 + cand->key;
    if(rk > 250) rk = 250;
    int tb = gQuickTb > 250 ? 250 : gQuickTb;
    int epB = gQuickEp > 255 ? 255 : gQuickEp;
    qres[qn].pack = cand->pack; qres[qn].len = cand->len; qres[qn].key = cand->key; qres[qn].d1 = cand->d1; qres[qn].rankKey = (u8)rk; qres[qn].tb = (u8)tb; qres[qn].epB = (u8)epB; qn++;
  }
  // Counting sort quick results by (rank key, endpoint bound, endpoint yield, phase-1
  // part): best quick total first, then the smallest endpoint bound the dive brushed,
  // then the most endpoints seen, then smallest phase-1 part. All passes are stable.
  static QRes qsorted[8192];
  int cnt[256];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < qn; i++) cnt[qres[i].d1]++;
  int pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < qn; i++) qsorted[cnt[qres[i].d1]++] = qres[i];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < qn; i++) cnt[255 - qsorted[i].epB]++;
  pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < qn; i++) qres[cnt[255 - qsorted[i].epB]++] = qsorted[i];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < qn; i++) cnt[qres[i].tb]++;
  pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < qn; i++) qsorted[cnt[qres[i].tb]++] = qres[i];
  for(int i = 0; i < 256; i++) cnt[i] = 0;
  for(int i = 0; i < qn; i++) cnt[qsorted[i].rankKey]++;
  pos = 0;
  for(int k = 0; k < 256; k++){ int c = cnt[k]; cnt[k] = pos; pos += c; }
  for(int i = 0; i < qn; i++) qres[cnt[qsorted[i].rankKey]++] = qsorted[i];
  for(int i = 0; i < qn; i++) qsorted[i] = qres[i];
  int keep = cfgPmDeepN;
  if(keep > 24) keep = 24;
  if(keep > qn) keep = qn;
  dir->deepN = 0;
  for(int i = 0; i < keep; i++){
    u8 cp[8], co[8], ep[12], eo[12];
    dirCubie(dir, cp, co, ep, eo);
    u8 prefix[4];
    for(int j = 0; j < qsorted[i].len; j++){ prefix[j] = (u8)((qsorted[i].pack >> (5 * j)) & 31); applyMoveCubie(cp, co, ep, eo, prefix[j]); }
    Dir *dd = alloc(sizeof(Dir));
    setupPremoveDir(dd, dir, cp, co, ep, eo, prefix, qsorted[i].len, 1);
    dir->deep[dir->deepN++] = dd;
  }
  dir->pmDone = 1;
  dir->deepDone = dir->deepN == 0;
  return exportBest(sl, bestLen);
}
// Deep premove phase of one direction: feed the kept premove searches breadth-first by
// level, so every kept prefix finishes its cheap shallow levels before any prefix is
// driven deep. The pick is the search whose next incomplete level is smallest (rank
// order breaks ties). Resumable across calls. Returns the slot's best length on
// improvement, else -1.
__attribute__((export_name("premoveDeep"))) int premoveDeep(int slot, int di, int budget, int bestLen){
  Slot *sl = &slots[slot];
  Dir *dir = &sl->dirs[di];
  curSlot = sl;
  bestLenRun = bestLen;
  if(!dir->pmDone || dir->deepDone) return exportBest(sl, bestLen);
  u64 end = nodeClock + (u64)budget;
  while(nodeClock < end){
    Dir *pick = 0;
    int pickScore = 100000;
    for(int i = 0; i < dir->deepN; i++){
      Dir *dd = dir->deep[i];
      if(dd->proven) continue;
      recPrefix = dd->prefix; recPrefixLen = dd->prefixLen;
      if(dd->lbRoot >= effBest()){ dd->proven = 1; continue; }
      int nl = 99;
      int lmax = effBest() - 1; if(lmax > 16) lmax = 16;
      for(int L = dd->d1min; L <= lmax; L++){
        if(!dd->levelDone[L] && levelNeeded(dd, L)){ nl = L; break; }
      }
      if(nl == 99){ if(dd->retryN == 0) dd->proven = 1; else nl = 17; }
      // Breadth by level, but focus deep levels on the best-ranked prefixes: every
      // prefix finishes level 11 (a complete prefix slice of the parent L14 tree),
      // the best three finish 12.
      int score = nl * 100 + i;
      if(nl >= 12 && i >= 3) score += 5000;
      if(score < pickScore){ pickScore = score; pick = dd; }
    }
    if(!pick){ dir->deepDone = 1; break; }
    u64 slice = end - nodeClock;
    if(slice > 1000000) slice = 1000000;
    u64 before = nodeClock;
    runDir(pick, slice);
    dir->pmNodes += nodeClock - before;
    if(nodeClock == before) pick->proven = 1;
  }
  recPrefix = dir->prefix; recPrefixLen = dir->prefixLen;
  return exportBest(sl, bestLen);
}
__attribute__((export_name("pmStat"))) int pmStat(int slot, int di, int which){
  Dir *dir = &slots[slot].dirs[di];
  if(which == 0) return dir->pmCand;
  if(which == 1) return dir->pmQuick;
  if(which == 2) return dir->pmQuickImp;
  if(which == 3) return (int)dir->pmNodes;
  if(which == 4) return dir->deepDone;
  if(which == 5) return dir->deepN;
  if(which == 6) return dir->pmDone;
  if(which == 8) return dir->pmQuickFound;
  if(which == 9) return dir->pmBestQt;
  if(which == 10){
    int done12 = 0;
    for(int i = 0; i < dir->deepN; i++) if(dir->deep[i]->proven || dir->deep[i]->levelDone[12]) done12++;
    return done12;
  }
  if(which == 11){
    int done11 = 0;
    for(int i = 0; i < dir->deepN; i++) if(dir->deep[i]->proven || dir->deep[i]->levelDone[11]) done11++;
    return done11;
  }
  int best = 99;
  for(int i = 0; i < dir->deepN; i++) if(dir->deep[i]->bestFound < best) best = dir->deep[i]->bestFound;
  return best;
}
__attribute__((export_name("dirEndpoints"))) int dirEndpoints(int slot, int di){ return slots[slot].dirs[di].endpoints; }
__attribute__((export_name("improveInfo"))) int improveInfo(int slot){ return slots[slot].bestPrefixLen * 100 + slots[slot].bestL1; }
// Runs both directions of a slot under a node budget, pruning against bestLen (the cube's
// incumbent). Returns the new slot best length when it improves below bestLen, else -1.
// The improving sequence (rotated frame, inverse already undone) is written to outPtr.
__attribute__((export_name("solve"))) int solve(int slot, int budget, int bestLen){
  Slot *sl = &slots[slot];
  curSlot = sl;
  bestLenRun = bestLen;
  int before = sl->bestLenLocal;
  u64 endClock = nodeClock + (u64)budget;
  while(nodeClock < endClock){
    Dir *pick = 0;
    int pickGap = -1;
    for(int di = 0; di < 2; di++){
      Dir *dir = &sl->dirs[di];
      if(dir->proven) continue;
      if(dir->stalledBest == bestLenRun) continue;
      int gap = bestLenRun - dir->lbRoot;
      if(gap <= 0){ dir->proven = 1; continue; }
      int score = gap * 1000000 - (int)(dir->nodes / 1000);
      if(!pick || score > pickGap){ pick = dir; pickGap = score; }
    }
    if(!pick) break;
    u64 slice = endClock - nodeClock;
    if(slice > 200000) slice = 200000;
    u64 beforeNodes = nodeClock;
    runDir(pick, slice);
    if(nodeClock == beforeNodes) pick->stalledBest = bestLenRun;
  }
  if(sl->dirs[0].proven && sl->dirs[1].proven) sl->proven = 1;
  (void)before;
  return exportBest(sl, bestLen);
}
// Guaranteed incumbent: classic Kociemba phase-1 IDA* (depth limit from d1min upward,
// prune dist1 > remaining) with exact phase 2 at endpoints. Finds a first solution fast;
// the total-bound DFS then improves it under a finite bestLen.
static int fbDfs(Dir *dir, int d, int L1, int twist, int flip, int slice, int cp, int last, u8 *epA){
  nodeClock++;
  if(curSlot->bestLenLocal < 99) return 1;
  int d1 = dist1Of(twist, flip, slice);
  if(d1 > L1 - d) return 0;
  if(d == L1){
    if(d > 0 && IN2[path1[d - 1]]) return 0;
    int epc = rankEp8(epA), spc = rankSp4(epA);
    if(!dir->memo->ready) memoInit(dir->memo);
    int slot = memoSlot(dir->memo, (u32)cp * 40320 + epc, spc * 7 + last, 1);
    int lb2 = cornerSlice[cp * 24 + spc];
    int lb2e = edgeSlice[epc * 24 + spc]; if(lb2e > lb2) lb2 = lb2e;
    bestLenRun = 99;
    solvePhase2(cp, epc, spc, last, L1, slot, lb2);
    return curSlot->bestLenLocal < 99;
  }
  const u8 *next = NEXT1[last];
  int nn = NEXT1N[last];
  int mv[18], key[18], ord[18];
  const u16 *tm = &twistMove[twist * 18], *fm = &flipMove[flip * 18], *sm = &sliceMove[slice * 18];
  int cnt = 0;
  for(int k = 0; k < nn; k++){
    int m = next[k];
    int d1c = dist1Of(tm[m], fm[m], sm[m]);
    if(d1c > L1 - d - 1) continue;
    mv[cnt] = m; key[cnt] = d1c; ord[cnt] = cnt; cnt++;
  }
  for(int i = 1; i < cnt; i++){
    int v = ord[i], sv = key[v], j = i - 1;
    while(j >= 0 && key[ord[j]] > sv){ ord[j + 1] = ord[j]; j--; }
    ord[j + 1] = v;
  }
  for(int i = 0; i < cnt; i++){
    int m = mv[ord[i]];
    path1[d] = m;
    const u8 *q = moveEp[m];
    u8 epB[12];
    for(int t = 0; t < 12; t++) epB[t] = epA[q[t]];
    if(fbDfs(dir, d + 1, L1, tm[m], fm[m], sm[m], cornerMove[cp * 18 + m], m / 3, epB)) return 1;
  }
  return 0;
}
__attribute__((export_name("fallback"))) int fallback(int slot){
  Slot *sl = &slots[slot];
  curSlot = sl;
  recPrefix = 0; recPrefixLen = 0;
  int savedSubcap = p2Subcap;
  p2Subcap = 5000000;
  sliceEnd = nodeClock + 400000000ull;
  sliceAbort = 0;
  for(int di = 0; di < 2 && sl->bestLenLocal >= 99; di++){
    Dir *dir = &sl->dirs[di];
    curDir = dir;
    u8 epA[12];
    for(int i = 0; i < 12; i++) epA[i] = dir->ep0[i];
    for(int L1 = dir->d1min; L1 <= 16 && sl->bestLenLocal >= 99; L1++){
      fbDfs(dir, 0, L1, dir->twist0, dir->flip0, dir->slice0, dir->cp0, 6, epA);
    }
  }
  p2Subcap = savedSubcap;
  for(int i = 0; i < sl->bestLenLocal && i < 32; i++) outBuf[i] = sl->bestMoves[i];
  return sl->bestLenLocal;
}
