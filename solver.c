// Two-phase Rubik's Cube solver in C, compiled to WebAssembly.
// Build: clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry -Wl,--export-memory -Wl,--strip-all solver.c -o solver.wasm
// Phase 1 drives twist/flip/slice to the subgroup <U,D,R2,F2,L2,B2>; phase 2 finishes inside it.
// Bounds: coordinate pruning tables (twist/flip/slice pairs, combined per-node move rows),
// corner/edge ball bounds, and edge-triple relaxations (fE, pdbSU). Pattern-database builders
// for corners (cp x twist) and 6-edge subsets are included but not built at init: measured on
// the practice set they pruned under 1% of expansions while costing ~13 s of init, so the
// search runs without them and init stays near 2.5 s. Phase 2 proves the exact optimum per
// endpoint with IDA* and an unrestricted meet-in-the-middle table (depth 8).
// Search budgets count nodes, never the clock, so runs are deterministic.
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
static u8 moveEp[18][12];
static u16 *twistMove, *flipMove, *sliceMove, *cornerMove, *edgeMove, *slicePermMove, *urtoulMove, *ubtodfMove;
static u32 *rankTrans; static u8 *deltaBits;
static u8 moveDelta[18][12];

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

}

// ---- pruning tables ----
static u8 *twistSlice, *flipSlice, *flipTwist, *cornerDistAll, *cornerSlice, *edgeSlice;
static u8 *lvlBound[17], *ballE3[17], *ballE3u2[17], *fE, *pdbSU1, *pdbSU2;
static u8 *tsMovePrun, *fsMovePrun, *cornerBoundMove, *edgeBoundMove, *edgeBoundMove2;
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

static void buildPruning(void){
  static const u8 ALL18[18] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17};
  twistSlice = bfsPair(twistMove, 2187, sliceMove, 495, 0, 0, ALL18, 18, 99);
  flipSlice = bfsPair(flipMove, 2048, sliceMove, 495, 0, 0, ALL18, 18, 99);
  flipTwist = bfsPair(twistMove, 2187, flipMove, 2048, 0, 0, ALL18, 18, 12);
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
  // Combined per-node-row tables: for a fixed node, the 18 move entries sit in one cache line.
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
  cornerBoundMove = alloc(17 * 40320 * 18);
  for(int rem = 0; rem <= 16; rem++) for(int cp = 0; cp < 40320; cp++){
    int base = (rem * 40320 + cp) * 18;
    for(int m = 0; m < 18; m++) cornerBoundMove[base + m] = lvlBound[rem][cornerMove[cp * 18 + m]];
  }
  edgeBoundMove = alloc(17 * 1320 * 18);
  edgeBoundMove2 = alloc(17 * 1320 * 18);
  for(int rem = 0; rem <= 16; rem++) for(int u = 0; u < 1320; u++){
    int base = (rem * 1320 + u) * 18;
    for(int m = 0; m < 18; m++){
      edgeBoundMove[base + m] = ballE3[rem][urtoulMove[u * 18 + m]];
      edgeBoundMove2[base + m] = ballE3u2[rem][ubtodfMove[u * 18 + m]];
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
  unsigned char *mark = allocMark();
  buildEdgeTrans();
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
  mitmInsert(0, 0, 0);
  // Level-synchronous BFS by scanning the hash for entries of the current depth;
  // entries inserted during a scan carry depth d+1 and are skipped until the next scan.
  for(int d = 0; d < MITM_D; d++){
    for(int s = 0; s < CAP; s++){
      u32 key = mitmKeys[s];
      if(key == 4294967295u) continue;
      u64 val = mitmVals[s];
      if((int)(val >> 60) != d) continue;
      int sp = mitmSp[s];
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
      }
    }
  }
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
static u8 inBuf[54];
static u8 outBuf[64];
static u64 nodeClock = 0, sliceEnd = 0;
static int sliceAbort = 0;
static int bestLenRun = 99;
static int p2Subcap = 80000;
static int orderMode = 0; // 0: est primary, 1: dist1 primary
static u64 statP1 = 0, statP2 = 0;
static int p2sub = 0, p2Abort = 0;
static u8 path1[24], path2[48], p2Tail[32];
static int p2TailLen = 0;

static int dist1Of(int twist, int flip, int slice){
  int b = twistSlice[twist * 495 + slice];
  int b2 = flipSlice[flip * 495 + slice]; if(b2 > b) b = b2;
  int b3 = flipTwist[twist * 2048 + flip]; if(b3 > b) b = b3;
  return b;
}
static inline int pdbHOf(int cp, int twist, int eA, int eB){
  int h = pdbGet(cornerPDB, (u32)cp * 2187 + twist);
  int ha = pdbGet(edgePDB, eA); if(ha > h) h = ha;
  int hb = pdbGet(edgePDBB, eB);
  if(hb > h) h = hb;
  return h;
}

typedef struct {
  int cap, mask, count;
  u32 *kA; u16 *kB;
  short *proven, *exact, *aborted, *queued;
  u64 *pack0, *pack1;
} Memo;
static void memoInit(Memo *m){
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

typedef struct { int cp, ep, sp, last, L1, abortedCap; u8 path[17]; } Retry;
typedef struct Level Level;
struct Level {
  int L1, sp, done;
  u64 nodes; int endpoints;
  int fTwist[24], fFlip[24], fSlice[24], fCp[24], fU1[24], fU2[24];
  int fLast[24], fIdx[24], fN[24], fMove[24], fEpc[24], fSpc[24], fEst[24], fAb[24];
  u8 epSt[24 * 12], eoSt[24 * 12];
  int cTwist[24 * 18], cFlip[24 * 18], cSlice[24 * 18], cCp[24 * 18], cU1[24 * 18], cU2[24 * 18];
  int cMove[24 * 18], cKey[24 * 18], cOrd[24 * 18], cEpc[24 * 18], cSpc[24 * 18];
};
typedef struct Dir Dir;
typedef struct { u64 *ka, *kb; u8 *pb; int mask; } TT;
struct Dir {
  int inv;
  int twist0, flip0, slice0, cp0, u10, u20, eA0, eB0, d1min, lbRoot, pdbH0;
  u8 ep0[12], eo0[12];
  Level *levels[17];
  Memo memo; int memoReady;
  TT tt; int ttReady;
  Retry *retries; int retryN, retryCap;
  int proven, stalledBest, bestFound;
  u64 nodes; int endpoints;
};
typedef struct {
  Dir dirs[2];
  int ready, lbMin, lbMax, proven;
  u8 bestMoves[32]; int bestLenLocal;
  u64 nodes; int endpoints;
} Slot;
#define MAXSLOTS 30
static Slot slots[MAXSLOTS];
static Slot *curSlot = 0;
static Dir *curDir = 0;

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
// Records path1[0..L1) + path2[0..depth2) + mitmSeq[0..mitmLen); returns merged length.
static int recordCandidate(int L1, int depth2, int mitmLen){
  u8 cand[96];
  int n = 0;
  for(int i = 0; i < L1; i++) cand[n++] = path1[i];
  for(int i = 0; i < depth2; i++) cand[n++] = path2[i];
  for(int i = 0; i < mitmLen; i++) cand[n++] = mitmSeq[i];
  u8 merged[96];
  int len = mergeSeq(cand, n, merged);
  p2TailLen = len - L1;
  for(int i = 0; i < p2TailLen; i++) p2Tail[i] = merged[L1 + i];
  if(len < curDir->bestFound) curDir->bestFound = len;
  if(len < bestLenRun){
    bestLenRun = len;
    if(len < curSlot->bestLenLocal){
      curSlot->bestLenLocal = len;
      if(curDir->inv){
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = INV_MOVE[merged[len - 1 - i]];
      } else {
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = merged[i];
      }
    }
  }
  return len;
}
// Records an endpoint solution from memo: path1[0..L1) + p2Tail.
static int recordFromTail(int L1){
  u8 cand[96];
  int n = 0;
  for(int i = 0; i < L1; i++) cand[n++] = path1[i];
  for(int i = 0; i < p2TailLen; i++) cand[n++] = p2Tail[i];
  u8 merged[96];
  int len = mergeSeq(cand, n, merged);
  if(len < curDir->bestFound) curDir->bestFound = len;
  if(len < bestLenRun){
    bestLenRun = len;
    if(len < curSlot->bestLenLocal){
      curSlot->bestLenLocal = len;
      if(curDir->inv){
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = INV_MOVE[merged[len - 1 - i]];
      } else {
        for(int i = 0; i < len; i++) curSlot->bestMoves[i] = merged[i];
      }
    }
  }
  return len;
}

static int phase2DFS(int depth, int cp, int ep, int sp, int last, int lambda, int L1){
  nodeClock++;
  statP2++;
  if(nodeClock >= sliceEnd){ sliceAbort = 1; return 0; }
  if(++p2sub > p2Subcap){ p2Abort = 1; return 0; }
  int lb = cornerSlice[cp * 24 + sp];
  int lb2 = edgeSlice[ep * 24 + sp]; if(lb2 > lb) lb = lb2;
  if(depth + lb > lambda) return 0;
  if(lb == 0){ recordCandidate(L1, depth, 0); return 1; }
  i64 packed = lb <= MITM_D ? mitmLookup(cp, ep, sp) : -1;
  if(packed >= 0){
    int ml = mitmDecode((u64)packed);
    if(depth + ml > lambda) return 0;
    if(ml == 0 || mitmSeq[0] / 3 != last){ recordCandidate(L1, depth, ml); return 1; }
  }
  const u8 *next = NEXT2[last];
  int n = NEXT2N[last];
  int cM[10], cC[10], cE[10], cS[10], score[10], idx[10];
  const u16 *cm = &cornerMove[cp * 18], *em = &edgeMove[ep * 18], *sm = &slicePermMove[sp * 18];
  for(int k = 0; k < n; k++){
    int m = next[k];
    cM[k] = m; cC[k] = cm[m]; cE[k] = em[m]; cS[k] = sm[m];
    int s1 = cornerSlice[cC[k] * 24 + cS[k]], s2 = edgeSlice[cE[k] * 24 + cS[k]];
    score[k] = s1 > s2 ? s1 : s2;
    idx[k] = k;
  }
  for(int i = 1; i < n; i++){
    int v = idx[i], sv = score[v], j = i - 1;
    while(j >= 0 && score[idx[j]] > sv){ idx[j + 1] = idx[j]; j--; }
    idx[j + 1] = v;
  }
  for(int ii = 0; ii < n; ii++){
    int k = idx[ii];
    if(depth + 1 + score[k] > lambda) continue;
    path2[depth] = cM[k];
    if(phase2DFS(depth + 1, cC[k], cE[k], cS[k], cM[k] / 3, lambda, L1)) return 1;
    if(sliceAbort || p2Abort) return 0;
  }
  return 0;
}
// 1 = exact optimum recorded, 0 = proven no improvement at cap, -1 = slice abort, -2 = subcap abort.
static int solvePhase2(int cp, int ep, int sp, int last, int L1, int slot, int lb2){
  int cap = bestLenRun - L1 - 1;
  p2sub = 0; p2Abort = 0;
  int proven = slot >= 0 ? curDir->memo.proven[slot] : -1;
  int lambda = lb2 > proven + 1 ? lb2 : proven + 1;
  for(; lambda <= cap; lambda++){
    int found = phase2DFS(0, cp, ep, sp, last, lambda, L1);
    if(sliceAbort){ if(slot >= 0) curDir->memo.proven[slot] = lambda - 1; return -1; }
    if(p2Abort){ if(slot >= 0){ curDir->memo.proven[slot] = lambda - 1; curDir->memo.aborted[slot] = cap; } return -2; }
    if(found){
      if(slot >= 0){ curDir->memo.exact[slot] = p2TailLen; memoPackSeq(&curDir->memo, slot); curDir->memo.aborted[slot] = -1; }
      return 1;
    }
    if(slot >= 0) curDir->memo.proven[slot] = lambda;
  }
  return 0;
}
static void pushRetry(Dir *dir, int slot, int cp, int ep, int sp, int last, int L1, int abortedCap){
  if(slot >= 0 && dir->memo.queued[slot] >= 0) return;
  if(dir->retryN == dir->retryCap){
    dir->retryCap = dir->retryCap ? dir->retryCap * 2 : 64;
    Retry *nr = alloc(dir->retryCap * sizeof(Retry));
    if(dir->retries) memcpy(nr, dir->retries, dir->retryN * sizeof(Retry));
    dir->retries = nr;
  }
  Retry *r = &dir->retries[dir->retryN++];
  r->cp = cp; r->ep = ep; r->sp = sp; r->last = last; r->L1 = L1; r->abortedCap = abortedCap;
  for(int i = 0; i < L1; i++) r->path[i] = path1[i];
  if(slot >= 0) dir->memo.queued[slot] = abortedCap;
}
// 0 = resolved, 1 = unresolved (subcap abort), 2 = slice abort.

// Phase-1 transposition table: a fully explored subtree proves "no endpoint below B" for the
// best length B in force at completion; revisiting the same (state, last face, remaining)
// with a best length <= B can be pruned outright. Proofs stay valid as the incumbent only drops.
static u64 hash64(u64 x){ x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 27; x *= 0x94d049bb133111ebull; x ^= x >> 31; return x; }
static void ttInit(TT *tt){
  int cap = 1 << 18;
  tt->ka = alloc(cap * 8); tt->kb = alloc(cap * 8); tt->pb = alloc(cap);
  for(int i = 0; i < cap; i++){ tt->ka[i] = ~0ull; tt->pb[i] = 0; }
  tt->mask = cap - 1;
}
static int ttLookup(TT *tt, u64 ka, u64 kb){
  int i = (int)(hash64(ka ^ kb * 0x9e3779b97f4a7c15ull) & (u64)tt->mask);
  for(int p = 0; p < 8; p++){
    int j = (i + p) & tt->mask;
    if(tt->ka[j] == ~0ull) return -1;
    if(tt->ka[j] == ka && tt->kb[j] == kb) return tt->pb[j];
  }
  return -1;
}
static void ttInsert(TT *tt, u64 ka, u64 kb, int pb){
  int i = (int)(hash64(ka ^ kb * 0x9e3779b97f4a7c15ull) & (u64)tt->mask);
  for(int p = 0; p < 8; p++){
    int j = (i + p) & tt->mask;
    if(tt->ka[j] == ~0ull){ tt->ka[j] = ka; tt->kb[j] = kb; tt->pb[j] = (u8)pb; return; }
    if(tt->ka[j] == ka && tt->kb[j] == kb){ if(pb > tt->pb[j]) tt->pb[j] = (u8)pb; return; }
  }
}
static u64 packEp(const u8 *ep){
  u64 v = 0;
  for(int i = 0; i < 12; i++) v |= (u64)ep[i] << (4 * i);
  return v;
}
static int abortSeq = 0;

static int processEndpoint(Level *tr, int d){
  Dir *dir = curDir;
  if(d > 0 && IN2[tr->fMove[d - 1]]) return 0;
  int L1 = d;
  int cap = bestLenRun - L1 - 1;
  if(cap < 0) return 0;
  int cp = tr->fCp[d], epc = tr->fEpc[d], spc = tr->fSpc[d];
  int last = d == 0 ? 6 : tr->fMove[d - 1] / 3;
  if(!dir->memoReady){ memoInit(&dir->memo); dir->memoReady = 1; }
  Memo *memo = &dir->memo;
  int slot = memoSlot(memo, (u32)cp * 40320 + epc, spc * 7 + last, 1);
  if(slot >= 0 && memo->exact[slot] >= 0){
    int e = memo->exact[slot];
    if(L1 + e < bestLenRun){
      for(int i = 0; i < L1; i++) path1[i] = tr->fMove[i];
      memoUnpackSeq(memo, slot, e);
      recordFromTail(L1);
    }
    return 0;
  }
  int lb2 = cornerSlice[cp * 24 + spc];
  int lb2e = edgeSlice[epc * 24 + spc]; if(lb2e > lb2) lb2 = lb2e;
  if(lb2 > cap){ if(slot >= 0 && cap > memo->proven[slot]) memo->proven[slot] = cap; return 0; }
  if(slot >= 0 && memo->proven[slot] >= cap) return 0;
  for(int i = 0; i < L1; i++) path1[i] = tr->fMove[i];
  if(slot >= 0 && memo->aborted[slot] >= 0 && cap >= memo->aborted[slot]){
    pushRetry(dir, slot, cp, epc, spc, last, L1, memo->aborted[slot]);
    return 1;
  }
  dir->endpoints++; curSlot->endpoints++;
  int r = solvePhase2(cp, epc, spc, last, L1, slot, lb2);
  if(r == -1) return 2;
  if(r == -2){ pushRetry(dir, slot, cp, epc, spc, last, L1, cap); return 1; }
  return 0;
}
static void processRetries(Dir *dir){
  if(dir->retryN == 0) return;
  Memo *memo = &dir->memo;
  int keep = 0;
  for(int i = 0; i < dir->retryN; i++){
    Retry *e = &dir->retries[i];
    if(sliceAbort){ dir->retries[keep++] = *e; continue; }
    int cap = bestLenRun - e->L1 - 1;
    int slot = memoSlot(memo, (u32)e->cp * 40320 + e->ep, e->sp * 7 + e->last, 0);
    int drop = 0;
    if(cap < 0) drop = 1;
    else if(slot >= 0 && memo->exact[slot] >= 0){
      int ex = memo->exact[slot];
      if(e->L1 + ex < bestLenRun){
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
      dir->endpoints++; curSlot->endpoints++;
      int r = solvePhase2(e->cp, e->ep, e->sp, e->last, e->L1, slot, lb2);
      if(r == -1){ /* slice abort: keep */ }
      else if(r == -2){ e->abortedCap = cap; if(slot >= 0) memo->queued[slot] = cap; }
      else drop = 1;
    }
    if(drop){ if(slot >= 0) memo->queued[slot] = -1; }
    else dir->retries[keep++] = *e;
  }
  dir->retryN = keep;
}

// Phase-1 level search: exact phase-1 lengths in ascending order, resumable iterative DFS.
// Children carry twist/flip/slice/corner/edge-triple coordinates; every prune is taken against
// the cube's current best length, so a finished level stays a valid proof. Bounds: dist1 pair
// tables, lvlBound/ballE3 child estimates, fE/pdbSU relaxations and the pattern databases at
// node entry. Endpoints are finished exactly (IDA* + MITM) with memoization.
static Level *makeLevel(Dir *dir, int L1){
  Level *lv = dir->levels[L1];
  if(!lv){ lv = alloc(sizeof(Level)); dir->levels[L1] = lv; }
  lv->L1 = L1; lv->sp = 1; lv->done = 0; lv->nodes = 0; lv->endpoints = 0;
  for(int i = 0; i < 12; i++) lv->epSt[i] = dir->ep0[i];
  lv->fTwist[0] = dir->twist0; lv->fFlip[0] = dir->flip0; lv->fSlice[0] = dir->slice0; lv->fCp[0] = dir->cp0;
  lv->fU1[0] = dir->u10; lv->fU2[0] = dir->u20;
  lv->fEpc[0] = rankLehmer(dir->ep0, 8, 0); lv->fSpc[0] = rankLehmer(dir->ep0, 4, 8);
  lv->fLast[0] = 6; lv->fIdx[0] = -1; lv->fEst[0] = 0;
  return lv;
}
static void runLevel(Level *lv){
  int L1 = lv->L1;
  while(lv->sp > 0){
    int d = lv->sp - 1;
    if(lv->fIdx[d] == -1){
      if(nodeClock >= sliceEnd){ sliceAbort = 1; abortSeq++; return; }
      nodeClock++;
      lv->nodes++;
      int rem = L1 - d;
      if(rem == 0){
        lv->endpoints++;
        int r = processEndpoint(lv, d);
        if(r == 2){ abortSeq++; return; }
        lv->sp--;
        continue;
      }
      int twist = lv->fTwist[d], flip = lv->fFlip[d], slice = lv->fSlice[d], cp = lv->fCp[d];
      int u1 = lv->fU1[d], u2 = lv->fU2[d];
      if(flipTwist[twist * 2048 + flip] > rem){ lv->sp--; continue; }
      if(lv->fEst[d] >= bestLenRun){ lv->sp--; continue; }
      {
        int fe = fE[u1 * 1320 + u2] - rem;
        int g2 = pdbSU1[slice * 1320 + u1] - rem; if(g2 > fe) fe = g2;
        int g3 = pdbSU2[slice * 1320 + u2] - rem; if(g3 > fe) fe = g3;
        if(L1 + fe >= bestLenRun){ lv->sp--; continue; }
      }
      statP1++;
      int rem1 = rem - 1;
      int b = d * 18;
      int capL1 = bestLenRun - L1 - 1;
      const u16 *tm = &twistMove[twist * 18], *fm = &flipMove[flip * 18], *sm = &sliceMove[slice * 18], *cm = &cornerMove[cp * 18];
      const u16 *u1m = &urtoulMove[u1 * 18], *u2m = &ubtodfMove[u2 * 18];
      const u8 *tsRow = &tsMovePrun[(twist * 495 + slice) * 18];
      const u8 *fsRow = &fsMovePrun[(flip * 495 + slice) * 18];
      const u8 *lbRow = lvlBound[rem1];
      const u8 *beRow = ballE3[rem1];
      const u8 *be2Row = ballE3u2[rem1];
      const u8 *next = NEXT1[lv->fLast[d]];
      int nn = NEXT1N[lv->fLast[d]];
      int cnt = 0;
      for(int k = 0; k < nn; k++){
        int m = next[k];
        int d1c = tsRow[m];
        if(d1c > rem1) continue;
        int v2 = fsRow[m]; if(v2 > d1c) d1c = v2;
        if(d1c > rem1) continue;
        int ct = tm[m], cf = fm[m], cs = sm[m];
        int ccp = cm[m];
        int j = b + cnt;
        if(rem1 == 0){
          const u8 *q = moveEp[m];
          int eb0 = d * 12;
          u8 eps[12];
          eps[8] = lv->epSt[eb0 + q[8]]; eps[9] = lv->epSt[eb0 + q[9]];
          eps[10] = lv->epSt[eb0 + q[10]]; eps[11] = lv->epSt[eb0 + q[11]];
          int spc = rankLehmer(eps, 4, 8);
          int csLb = cornerSlice[ccp * 24 + spc];
          if(csLb > capL1) continue;
          for(int i = 0; i < 8; i++) eps[i] = lv->epSt[eb0 + q[i]];
          int epc = rankLehmer(eps, 8, 0);
          int esLb = edgeSlice[epc * 24 + spc];
          int lb2 = csLb > esLb ? csLb : esLb;
          if(lb2 > capL1) continue;
          lv->cEpc[j] = epc; lv->cSpc[j] = spc; lv->cKey[j] = lb2;
        } else {
          int cu1 = u1m[m], cu2 = u2m[m];
          int lb = lbRow[ccp];
          int e1 = beRow[cu1]; if(e1 > lb) lb = e1;
          int e2 = be2Row[cu2]; if(e2 > lb) lb = e2;
          int est = L1 + lb;
          if(est >= bestLenRun) continue;
          lv->cU1[j] = cu1; lv->cU2[j] = cu2;
          lv->cKey[j] = orderMode == 1 ? d1c * 32 + lb : est * 32 + d1c;
        }
        lv->cTwist[j] = ct; lv->cFlip[j] = cf; lv->cSlice[j] = cs; lv->cCp[j] = ccp; lv->cMove[j] = m;
        cnt++;
      }
      for(int k = 0; k < cnt; k++) lv->cOrd[b + k] = k;
      for(int i = 1; i < cnt; i++){
        int v = lv->cOrd[b + i], sv = lv->cKey[b + v], j = i - 1;
        while(j >= 0 && lv->cKey[b + lv->cOrd[b + j]] > sv){ lv->cOrd[b + j + 1] = lv->cOrd[b + j]; j--; }
        lv->cOrd[b + j + 1] = v;
      }
      lv->fN[d] = cnt;
      lv->fIdx[d] = 0;
      if(cnt == 0) lv->sp--;
      continue;
    }
    if(lv->fIdx[d] < lv->fN[d]){
      int b = d * 18;
      int k = lv->cOrd[b + lv->fIdx[d]++];
      int m = lv->cMove[b + k];
      lv->fMove[d] = m;
      int nd = d + 1;
      lv->fTwist[nd] = lv->cTwist[b + k]; lv->fFlip[nd] = lv->cFlip[b + k]; lv->fSlice[nd] = lv->cSlice[b + k];
      lv->fCp[nd] = lv->cCp[b + k];
      lv->fU1[nd] = lv->cU1[b + k]; lv->fU2[nd] = lv->cU2[b + k];
      lv->fEst[nd] = nd < L1 ? lv->cKey[b + k] / 32 : L1 + lv->cKey[b + k];
      if(orderMode == 1 && nd < L1) lv->fEst[nd] = L1 + (lv->cKey[b + k] % 32);
      lv->fLast[nd] = m / 3; lv->fIdx[nd] = -1;
      if(nd < L1){
        const u8 *q = moveEp[m];
        int eb0 = d * 12, nb = nd * 12;
        for(int i = 0; i < 12; i++) lv->epSt[nb + i] = lv->epSt[eb0 + q[i]];
      } else {
        lv->fEpc[nd] = lv->cEpc[b + k]; lv->fSpc[nd] = lv->cSpc[b + k];
      }
      lv->sp++;
      continue;
    }
    lv->sp--;
  }
  lv->done = 1;
}
static int levelNeeded(Dir *dir, int L1){
  if(L1 > 16 || L1 >= bestLenRun) return 0;
  if(dir->pdbH0 >= bestLenRun) return 0;
  int lb = lvlBound[L1][dir->cp0];
  int eb = ballE3[L1][dir->u10]; if(eb > lb) lb = eb;
  int eb2 = ballE3u2[L1][dir->u20]; if(eb2 > lb) lb = eb2;
  int fe = fE[dir->u10 * 1320 + dir->u20] - L1; if(fe > lb) lb = fe;
  int g2 = pdbSU1[dir->slice0 * 1320 + dir->u10] - L1; if(g2 > lb) lb = g2;
  int g3 = pdbSU2[dir->slice0 * 1320 + dir->u20] - L1; if(g3 > lb) lb = g3;
  if(L1 + lb >= bestLenRun) return 0;
  return 1;
}
static void runDir(Dir *dir, u64 slice){
  curDir = dir;
  sliceEnd = nodeClock + slice;
  sliceAbort = 0;
  u64 start = nodeClock;
  if(dir->lbRoot >= bestLenRun){ dir->proven = 1; return; }
  processRetries(dir);
  while(nodeClock < sliceEnd){
    int L1max = bestLenRun - 1; if(L1max > 16) L1max = 16;
    Level *lv = 0;
    for(int L1 = dir->d1min; L1 <= L1max; L1++){
      if(!levelNeeded(dir, L1)) continue;
      Level *cand = dir->levels[L1];
      if(!cand || !cand->done){ lv = cand ? cand : makeLevel(dir, L1); break; }
    }
    if(!lv) break;
    runLevel(lv);
    if(sliceAbort) break;
  }
  dir->nodes += nodeClock - start;
  curSlot->nodes += nodeClock - start;
  int proven = bestLenRun <= dir->lbRoot;
  if(!proven && dir->retryN == 0){
    proven = 1;
    int L1max = bestLenRun - 1; if(L1max > 16) L1max = 16;
    for(int L1 = dir->d1min; L1 <= L1max; L1++){
      if(!levelNeeded(dir, L1)) continue;
      Level *lv = dir->levels[L1];
      if(!lv || !lv->done){ proven = 0; break; }
    }
  }
  if(proven) dir->proven = 1;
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
static void setupDir(Dir *dir, const u8 *cp, const u8 *co, const u8 *ep, const u8 *eo, int inv){
  dir->inv = inv;
  dir->twist0 = twistGet(co); dir->flip0 = flipGet(eo); dir->slice0 = sliceGet(ep);
  dir->cp0 = rankPerm(cp, 8);
  dir->u10 = edge3Get(ep, 0); dir->u20 = edge3Get(ep, 3);
  dir->eA0 = edgeSubGet(ep, eo, 0); dir->eB0 = edgeSubGet(ep, eo, 6);
  for(int i = 0; i < 12; i++){ dir->ep0[i] = ep[i]; dir->eo0[i] = eo[i]; }
  dir->d1min = dist1Of(dir->twist0, dir->flip0, dir->slice0);
  dir->pdbH0 = 0;
  int b = dir->d1min;
  int cd = cornerDistAll[dir->cp0]; if(cd > b) b = cd;
  int fe = fE[dir->u10 * 1320 + dir->u20]; if(fe > b) b = fe;
  int g2 = pdbSU1[dir->slice0 * 1320 + dir->u10]; if(g2 > b) b = g2;
  int g3 = pdbSU2[dir->slice0 * 1320 + dir->u20]; if(g3 > b) b = g3;
  if(dir->pdbH0 > b) b = dir->pdbH0;
  int kk = dir->d1min > 16 ? 16 : dir->d1min;
  int ballBest = ballBestFromC[kk][dir->cp0];
  int ve = ballBestFromE[kk][dir->u10]; if(ve < ballBest) ballBest = ve;
  int ve2 = ballBestFromE2[kk][dir->u20]; if(ve2 < ballBest) ballBest = ve2;
  if(fe < ballBest) ballBest = fe;
  if(ballBest > b) b = ballBest;
  dir->lbRoot = b;
  for(int L = 0; L < 17; L++) if(dir->levels[L]){ dir->levels[L]->done = 0; dir->levels[L]->sp = 0; }
  if(dir->memoReady) memoReset(&dir->memo);
  dir->retryN = 0;
  dir->proven = 0; dir->stalledBest = -1; dir->bestFound = 99;
  dir->nodes = 0; dir->endpoints = 0;
}

// ---- exports ----
__attribute__((export_name("initTables"))) int initTables(void){ buildMoveTables(); return 0; }
__attribute__((export_name("initPruning"))) int initPruning(void){ buildPruning(); return 0; }
__attribute__((export_name("initCornerPDB"))) int initCornerPDB(void){ return 0; }
__attribute__((export_name("initEdgePDB"))) int initEdgePDB(void){ return 0; }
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
  sl->ready = 1; sl->proven = 0; sl->bestLenLocal = 99; sl->nodes = 0; sl->endpoints = 0;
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
__attribute__((export_name("levelInfo"))) int levelInfo(int slot, int di, int L1, int which){
  Level *lv = slots[slot].dirs[di].levels[L1];
  if(!lv) return -1;
  if(which == 0) return lv->done;
  if(which == 1) return (int)lv->nodes;
  return lv->endpoints;
}
__attribute__((export_name("setOrderMode"))) void setOrderMode(int m){ orderMode = m; }
__attribute__((export_name("getBestFound"))) int getBestFound(int slot){
  int a = slots[slot].dirs[0].bestFound, b = slots[slot].dirs[1].bestFound;
  return a < b ? a : b;
}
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
  if(sl->bestLenLocal < bestLen && sl->bestLenLocal < before){
    for(int i = 0; i < sl->bestLenLocal; i++) outBuf[i] = sl->bestMoves[i];
    return sl->bestLenLocal;
  }
  if(sl->bestLenLocal < bestLen){
    for(int i = 0; i < sl->bestLenLocal; i++) outBuf[i] = sl->bestMoves[i];
    return sl->bestLenLocal;
  }
  return -1;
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
    int epc = rankLehmer(epA, 8, 0), spc = rankLehmer(epA, 4, 8);
    if(!dir->memoReady){ memoInit(&dir->memo); dir->memoReady = 1; }
    int slot = memoSlot(&dir->memo, (u32)cp * 40320 + epc, spc * 7 + last, 1);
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
