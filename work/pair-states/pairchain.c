// pairchain.c (Dingus111, 15 Dec 2026). Chains of leaves at exact integer points, in the world 3x+WD (WD=1: Collatz;
// negative starts = the 3x-1 world). Same leaf grammar as pairbox.c, evaluated on the actual integers:
// T_d(n) = n/2 or (3n+d)/2. Pair state (e,D) in units of d: Y = 3^e X - d*D, box 0<=e<=EMAX, |D|<=DMAX.
// At (state, X) search all leaves of depth <= K (relatives: forward i<=K, back p<i, integral slopes), take the first
// in the order M, F, S, C, move to the callee, repeat. Chain ends: MEET, OPEN (no leaf), SMALL (|X| < 2^SMALLBITS), LOOP.
// Controls: fate (cycle minimum by |.|) of each member is computed independently; a leaf must carry the fate pair.
// usage: pairchain WD EMAX DMAX K mode args...   modes: rand BITS N SEED RESMOD RES | range LO HI STEP | one X e D
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define KM 40
static int WD, EMAX, DMAX, K; static I pow2[120], pow3[80];
static I X[KM+2], Y[KM+2]; static int a[KM+2], b[KM+2];
typedef struct { I v; short s, d, i, p; } Rel;
#define CAP (1<<21)
static Rel *RX, *RY; static int nX, nY; static long overflow, anomaly;
static inline I ab(I z){ return z < 0 ? -z : z; }
static inline I Tm(I n, int *o){ if (n & 1){ *o = 1; return (3*n+WD)/2; } *o = 0; return n/2; }
static inline int md3(I z){ int r = (int)(z % 3); if (r < 0) r += 3; return r; }
static void back(I z, int i, int p, int odd, int maxodd, int cnt, I bound, Rel *out, int *n, const I *orb){
  if (p >= 1){ if (*n < CAP){ Rel *q = &out[(*n)++]; q->v = z; q->s = i-p; q->d = cnt-odd; q->i = i; q->p = p; } else overflow++; }
  if (p+1 > i-1) return;
  int rem = i-1-(p+1);
  I c1 = 2*z;
  if (!(p == 0 && c1 == orb[i-1]) && ab(c1)*pow2[rem] <= bound*pow3[rem]) back(c1, i, p+1, odd, maxodd, cnt, bound, out, n, orb);
  if (odd < maxodd){ I t = 2*z-WD; if (md3(t) == 0){ I c2 = t/3;
    if (!(p == 0 && c2 == orb[i-1]) && ab(c2)*pow2[rem] <= bound*pow3[rem]) back(c2, i, p+1, odd+1, maxodd, cnt, bound, out, n, orb); } }
}
static int cmp(const void *A, const void *B){ const Rel *x = A, *y = B; if (x->s != y->s) return x->s < y->s ? -1 : 1; if (x->v != y->v) return x->v < y->v ? -1 : 1; return 0; }
static int lower(const Rel *R, int n, int s, I v){ int lo = 0, hi = n; while (lo < hi){ int m = (lo+hi)/2; if (R[m].s < s || (R[m].s == s && R[m].v < v)) lo = m+1; else hi = m; } return lo; }
typedef struct { int type; int s, e2; long long D2; I base, partner; int crossed, back; } Leaf;   // type 0 none, 1 M, 2 call
static int e_;
static int better(int crossed, int backw, const Leaf *L){ int rk = (backw ? 2 : 0) + (crossed ? 1 : 0); int cur = L->type == 0 ? 99 : L->type == 1 ? -1 : (L->back ? 2 : 0) + (L->crossed ? 1 : 0); if (!backw && crossed) rk = 0; return rk < cur; }
static void match(const Rel *base, int nb, const Rel *P, int np, int baseIsX, Leaf *L){
  for (int t = 0; t < nb; t++){ const Rel *r = &base[t];
    int be = baseIsX ? r->d : e_ + r->d;
    if (be < 0 || !(pow3[be] < pow2[r->s])) continue;
    for (int e2 = 0; e2 <= EMAX; e2++){
      I tv = pow3[e2]*r->v; int j = lower(P, np, r->s, tv - (I)DMAX*WD);
      for (; j < np && P[j].s == r->s && P[j].v <= tv + (I)DMAX*WD; j++){
        int pe = baseIsX ? e_ + P[j].d : P[j].d;
        if (pe != be + e2){ anomaly++; continue; }
        I Dp = tv - P[j].v; if (Dp % WD) continue;
        if (e2 == 0 && Dp == 0){ L->type = 1; return; }
        int backw = (r->p || P[j].p);
        if (better(!baseIsX, backw, L)){ L->type = 2; L->s = r->s; L->e2 = e2; L->D2 = (long long)(Dp/WD); L->base = r->v; L->partner = P[j].v; L->crossed = !baseIsX; L->back = backw; }
      }
    }
  }
}
// all leaves of depth <= K at the integer point (e, D, x); returns best leaf
static Leaf eval(int e, long long D, I x){
  Leaf L; memset(&L, 0, sizeof L); e_ = e;
  X[0] = x; Y[0] = pow3[e]*x - (I)D*WD; a[0] = b[0] = 0;
  for (int i = 0; i < K; i++){ int o; X[i+1] = Tm(X[i], &o); a[i+1] = a[i]+o; Y[i+1] = Tm(Y[i], &o); b[i+1] = b[i]+o; }
  for (int i = 0; i <= K; i++) if (X[i] == Y[i] && a[i] == e + b[i]){ L.type = 1; return L; }
  I bound = 28*ab(x) + 64*WD; nX = nY = 0;
  for (int s = 1; s <= K; s++){ Rel *q = &RX[nX++]; q->v = X[s]; q->s = s; q->d = a[s]; q->i = s; q->p = 0; q = &RY[nY++]; q->v = Y[s]; q->s = s; q->d = b[s]; q->i = s; q->p = 0; }
  for (int i = 1; i <= K; i++){ back(X[i], i, 0, 0, a[i], a[i], bound, RX, &nX, X); back(Y[i], i, 0, 0, b[i]+e, b[i], bound, RY, &nY, Y); }
  qsort(RX, nX, sizeof(Rel), cmp); qsort(RY, nY, sizeof(Rel), cmp);
  match(RX, nX, RY, nY, 1, &L); if (L.type == 1) return L;
  match(RY, nY, RX, nX, 0, &L);
  return L;
}
static I fate(I n){ // minimum |.| element of the eventual cycle (signed), 0 if not found in 20000 steps
  I t = n, h = n; int o;
  for (int c = 0; c < 20000; c++){ t = Tm(t, &o); h = Tm(Tm(h, &o), &o); if (t == h){ I m = t, z = Tm(t, &o); while (z != t){ if (ab(z) < ab(m)) m = z; z = Tm(z, &o); } return m; } }
  return 0;
}
static int SMALLBITS = 24; static int VERB = 0;
static long viol = 0, thmviol = 0, thmchk = 0; static double thmslack = 1e9;
static int steps_to_m1(I n){ int o; for (int c = 0; c < 20000; c++){ if (n == -1) return c; n = Tm(n, &o); } return -1; }
// returns 1 MEET, 2 OPEN, 3 SMALL, 4 LOOP(cap); *calls = number of calls, *lag = total lag, *emaxseen
static int chain(int e, long long D, I x, int *calls, int *lag, int checkfate, int *mism){
  *calls = 0; *lag = 0; I fx = 0, fy = 0;
  if (checkfate){ fx = fate(x); fy = fate(pow3[e]*x - (I)D*WD); *mism = (fx != fy); }
  int mm = -1; if (checkfate && WD == 1 && fx != fy){ if (fx == -1) mm = steps_to_m1(x); else if (fy == -1) mm = steps_to_m1(pow3[e]*x - (I)D*WD); }
  for (int step = 0; step < 400; step++){
    if (mm >= 0 && step > 0){ double sl = e - (*lag)*0.3690702464 + mm; thmchk++; if (sl < thmslack) thmslack = sl; if (sl < 0) thmviol++; }
    if (!checkfate && ab(x) < pow2[SMALLBITS]) return 3;
    Leaf L = eval(e, D, x);
    if (VERB) printf("   at e=%d D=%lld X=%lld (Y=%lld): %s", e, D, (long long)x, (long long)(pow3[e]*x-(I)D*WD), L.type == 0 ? "OPEN\n" : L.type == 1 ? "MEET\n" : "");
    if (L.type == 0) return 2;
    if (L.type == 1){ if (checkfate && fx != fy){ viol++; printf("VIOLATION meet at mismatched pair x=%lld\n", (long long)x); } return 1; }
    int ne = L.e2; long long nD = L.D2; I nx = L.base;
    if (ne == 0 && nD > 0){ nx = L.partner; nD = -nD; }
    if (VERB) printf("call %s%s lag %d -> e=%d D=%lld X=%lld\n", L.crossed ? "crossed" : "straight", L.back ? "+back" : " forward", L.s, ne, nD, (long long)nx);
    if (checkfate){ I gx = fate(L.base), gy = fate(L.partner);   // base ~ X (straight) or ~ Y (crossed)
      if (!L.crossed ? (gx != fx || gy != fy) : (gx != fy || gy != fx)){ viol++; printf("VIOLATION fates at x=%lld\n", (long long)x); }
      fx = fate(nx); fy = fate(pow3[ne]*nx - (I)nD*WD); }
    (*calls)++; *lag += L.s; e = ne; D = nD; x = nx;
  }
  return 4;
}
static unsigned long long rs; static unsigned long long rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv){
  WD = atoi(argv[1]); EMAX = atoi(argv[2]); DMAX = atoi(argv[3]); K = atoi(argv[4]); const char *mode = argv[5];
  pow2[0] = 1; for (int i = 1; i < 119; i++) pow2[i] = pow2[i-1]*2; pow3[0] = 1; for (int i = 1; i < 78; i++) pow3[i] = pow3[i-1]*3;
  RX = malloc(sizeof(Rel)*CAP); RY = malloc(sizeof(Rel)*CAP);
  int calls, lag, mism = 0;
  if (!strcmp(mode, "one")){ VERB = 1; I x = atoll(argv[6]); int r = chain(atoi(argv[7]), atoll(argv[8]), x, &calls, &lag, 1, &mism);
    printf("end=%s calls=%d lag=%d fate-mismatch=%d violations=%ld\n", r==1?"MEET":r==2?"OPEN":r==3?"SMALL":"LOOP", calls, lag, mism, viol); return 0; }
  if (!strcmp(mode, "rand")){ int bits = atoi(argv[6]); long N = atol(argv[7]); rs = 88172645463325252ULL + atoll(argv[8]); int M = atoi(argv[9]), R = atoi(argv[10]); int e0 = atoi(argv[11]); long long D0 = atoll(argv[12]);
    long cnt[5] = {0}; long sc = 0, sl = 0; long hist[64] = {0};
    for (long t = 0; t < N; t++){ I x = ((I)rnd() << 64) | rnd(); x &= pow2[bits]-1; x |= pow2[bits-1]; x = x - (x % M) + R;
      int r = chain(e0, D0, x, &calls, &lag, 0, &mism); cnt[r]++; if (r == 2){ sc += calls; sl += lag; hist[calls < 63 ? calls : 63]++; } }
    printf("world 3x+%d box e<=%d |D|<=%d depth<=%d start (e,D)=(%d,%lld) X~2^%d X=%d mod %d N=%ld: MEET %ld OPEN %ld SMALL %ld LOOP %ld | mean calls before OPEN %.2f mean lag %.2f ovf=%ld\n", WD, EMAX, DMAX, K, e0, D0, bits, R, M, N, cnt[1], cnt[2], cnt[3], cnt[4], cnt[2] ? (double)sc/cnt[2] : 0, cnt[2] ? (double)sl/cnt[2] : 0, overflow);
    printf("  calls-before-OPEN histogram:"); for (int i = 0; i < 64; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]); printf("\n"); return 0; }
  if (!strcmp(mode, "range")){ long lo = atol(argv[6]), hi = atol(argv[7]), st = atol(argv[8]); int e0 = atoi(argv[9]); long long D0 = atoll(argv[10]);
    long n = 0, nm = 0, end[5][2]; memset(end, 0, sizeof end); int maxlag = 0, maxcalls = 0; long maxat = 0;
    for (long xv = lo; st > 0 ? xv <= hi : xv >= hi; xv += st){ I y = pow3[e0]*(I)xv - (I)D0*WD; if (fate(xv) == 0 || fate(y) == 0) continue;
      int r = chain(e0, D0, xv, &calls, &lag, 1, &mism); n++; nm += mism; end[r][mism]++; if (mism && lag > maxlag){ maxlag = lag; maxat = xv; } if (mism && calls > maxcalls) maxcalls = calls; }
    printf("world 3x+%d box e<=%d |D|<=%d depth<=%d state (%d,%lld) x from %ld to %ld step %ld: n=%ld fate-mismatched %ld (%.3f)\n", WD, EMAX, DMAX, K, e0, D0, lo, hi, st, n, nm, (double)nm/n);
    printf("  matched pairs end: MEET %ld OPEN %ld LOOP %ld | mismatched pairs end: MEET %ld OPEN %ld LOOP %ld | max calls %d, max total lag %d (x=%ld) | violations %ld ovf=%ld | bound e_n >= 0.369 S_n - m checked at %ld calls, violated %ld, least slack %.3f\n", end[1][0], end[2][0], end[4][0], end[1][1], end[2][1], end[4][1], maxcalls, maxlag, maxat, viol, overflow, thmchk, thmviol, thmslack); return 0; }
  return 1;
}
