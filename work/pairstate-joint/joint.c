// joint.c (Dingus137, 18 Dec 2026) -- exact 2-adic case split for a pair (x, y = 3^e0 x - D0) with call leaves
// into ANY low pair state (joint induction).  Derived from work/anton-one-family/pairforest.c (Dingus110).
// World d: T(n) = n/2 or (3n+d)/2.
// Cylinder x = r mod 2^k.  Affine joined maps on the cylinder: x' = phi(x): forward i <= k steps to X_i, then
// backward p <= i steps with a' <= a_i odd steps (the residue of X_i mod 3^a_i is fixed on the cylinder), so
// x' = 3^dl x / 2^s + c with s = i-p >= 0, dl = a_i - a' >= 0.  Same for y: y' = 3^dl' y / 2^s' + c', dl' >= -e0
// (y = 3^e0 x - D0 is fixed mod 3^e0, so Y_j is fixed mod 3^(b_j+e0)).
// Leaf: a pair (x', y') with s = s' in a state (e', D'): y' = 3^e' x' - D' (e' >= 0) or x' = 3^-e' y' - D' (e' < 0),
// e' = e0 + dl' - dl forced by the slopes, either merged (e' = 0, D' = 0) or |e'| <= E, |D'| <= Dmax and of smaller
// rank (min / prod / max of the two coordinates, compared by slope, ties by value at the representative).
// One representative decides: both sides are affine in u (x = rep + 2^k u) with equal slopes.
// usage: joint d e0 D0 K0 FR KMAX variants...     variant = E:Dmax:rank:grammar   rank m|p|M  grammar f(ull)|q(equal clock)|s(ingle family, as pairforest)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define KX 40
#define NMAX 4000000
static int WD, E0, K0, FR, KMAX; static long D0;
static I P2[127], P3[80];
typedef struct { I v; short s, dl, p, isnew; } Nd;
static Nd *LX, *LY; static int nx, ny;
static I X[KX+2], Y[KX+2]; static int a[KX+2], b[KX+2]; static int kk; static I xrep, yrep, BND;
typedef struct { int E; long Dmax; char rank, gram; } Var;
static Var V[16]; static int nv; static int EM; static long DM; static int NEEDALL; static int YEX; // y = 3^e0 x - D0 is fixed mod 3^e0 on the cylinder: e0 extra backward odd steps on the y side
static inline I Tm(I n, int *o){ if (n & 1){ *o = 1; return (3*n + WD)/2; } *o = 0; return n/2; }
static inline int md(I z, int m){ int r = (int)(z % m); if (r < 0) r += m; return r; }

static void back(Nd *L, int *n, I *Vv, int *cnt, int i, I z, int p, int ap, int ex){
  if (*n < NMAX && z <= BND){ Nd *q = &L[(*n)++]; q->v = z; q->s = i - p; q->dl = cnt[i] - ap; q->p = p; q->isnew = (i == kk); }
  if (p >= i) return;
  int rem = i - (p + 1);
  I c1 = 2*z;
  if (!(p == 0 && c1 == Vv[i-1]) && c1 * P2[rem] <= BND * P3[rem]) back(L, n, Vv, cnt, i, c1, p+1, ap, ex);
  if (ap + 1 <= cnt[i] + ex){
    I t = 2*z - WD;
    if (md(t, 3) == 0){ I c2 = t/3; if (c2 > 0 && !(p == 0 && c2 == Vv[i-1]) && c2 * P2[rem] <= BND * P3[rem]) back(L, n, Vv, cnt, i, c2, p+1, ap+1, ex); }
  }
}
static int cmpnd(const void *A, const void *B){ const Nd *p = A, *q = B; if (p->s != q->s) return p->s - q->s; return p->v < q->v ? -1 : (p->v > q->v ? 1 : 0); }
static inline int lt32(int A, int B){ // 3^A < 2^B ?
  if (A < 0) return B >= 0 ? 1 : 0; if (B < 0) return 0; return P3[A] < P2[B]; }

static int test(const Nd *xn, const Nd *yn, int e, I D){ // returns bitmask of variants this pair closes
  int m = 0; int merged = (e == 0 && D == 0);
  I aD = D < 0 ? -D : D; int ae = e < 0 ? -e : e;
  int s = xn->s, dl = xn->dl, dr = yn->dl;
  for (int v = 0; v < nv; v++){
    if (V[v].gram == 'q' && (xn->p != 0 || yn->p != 0)) continue;
    if (V[v].gram == 's'){
      if (!(D == 0 && ae == 1) && !merged) continue;
      if (merged){ if (xn->p == 0 && yn->p == 0) m |= 1 << v; continue; }
      I base = e > 0 ? xn->v : yn->v;
      if (s < 1 || kk - s < K0 || md(base, 1 << K0) != FR) continue;
      int d = e > 0 ? dl : dr + E0;     // base ~ x 3^d / 2^s
      if (lt32(d, s)) m |= 1 << v; continue;
    }
    if (merged){ m |= 1 << v; continue; }
    if (ae > V[v].E || aD > V[v].Dmax) continue;
    int ok = 0;
    if (V[v].rank == 'm'){
      if (e >= 0){ ok = (dl == 0 && s == 0) ? (xn->v < xrep) : lt32(dl, s); }
      else { ok = (E0 + dr == 0 && s == 0) ? (yn->v < xrep) : lt32(E0 + dr, s); }
    } else if (V[v].rank == 'M'){
      if (e >= 0){ ok = (dr == 0 && s == 0) ? (yn->v < yrep) : lt32(dr, s); }
      else { ok = (dl == E0 && s == 0) ? (xn->v < yrep) : lt32(dl - E0, s); }
    } else {
      if (dl + dr == 0 && s == 0){ I c1 = xn->v - xrep, c2 = yn->v - yrep; ok = (c1 * yrep + c2 * xn->v) < 0; }
      else ok = lt32(dl + dr, 2*s);
    }
    if (ok) m |= 1 << v;
  }
  return m;
}

static int search(I x, int k, int have, int all){
  kk = k; xrep = x; yrep = P3[E0]*x - D0; BND = P3[EM + 1] * x;
  X[0] = x; Y[0] = yrep; a[0] = b[0] = 0;
  for (int i = 0; i < k; i++){ int o; X[i+1] = Tm(X[i], &o); a[i+1] = a[i] + o; Y[i+1] = Tm(Y[i], &o); b[i+1] = b[i] + o; }
  nx = ny = 0;
  for (int i = 0; i <= k; i++){ back(LX, &nx, X, a, i, X[i], 0, 0, 0); back(LY, &ny, Y, b, i, Y[i], 0, 0, YEX); }
  if (nx >= NMAX || ny >= NMAX){ fprintf(stderr, "node overflow\n"); exit(1); }
  qsort(LY, ny, sizeof(Nd), cmpnd);
  int found = have;
  for (int t = 0; t < nx && found != all; t++){
    Nd *xn = &LX[t];
    for (int e = -EM; e <= EM; e++){
      int dr = xn->dl + e - E0; if (dr < -YEX) continue;
      I lo, hi;
      if (e >= 0){ lo = P3[e]*xn->v - DM; hi = P3[e]*xn->v + DM; }
      else { I m3 = P3[-e]; lo = (xn->v - DM) / m3 - 1; hi = (xn->v + DM) / m3 + 1; }
      // first index with (s, v) >= (xn->s, lo)
      int L = 0, R = ny;
      while (L < R){ int M = (L + R) / 2; if (LY[M].s < xn->s || (LY[M].s == xn->s && LY[M].v < lo)) L = M + 1; else R = M; }
      for (int u = L; u < ny && LY[u].s == xn->s && LY[u].v <= hi; u++){
        Nd *yn = &LY[u]; if (yn->dl != dr) continue; if (!NEEDALL && !xn->isnew && !yn->isnew) continue;
        I D = e >= 0 ? P3[e]*xn->v - yn->v : P3[-e]*yn->v - xn->v;
        if (D > DM || D < -DM) continue;
        found |= test(xn, yn, e, D);
      }
    }
  }
  return found;
}

typedef struct { unsigned long long r; unsigned short fl; } Cyl;
int main(int argc, char **argv){
  if (argc < 8){ fprintf(stderr, "usage\n"); return 1; }
  WD = atoi(argv[1]); E0 = atoi(argv[2]); D0 = atol(argv[3]); K0 = atoi(argv[4]); FR = atoi(argv[5]); KMAX = atoi(argv[6]);
  for (int i = 7; i < argc && nv < 16; i++){ int E; long Dm; char rk, g; if (sscanf(argv[i], "%d:%ld:%c:%c", &E, &Dm, &rk, &g) != 4) return 1; V[nv].E = E; V[nv].Dmax = Dm; V[nv].rank = rk; V[nv].gram = g; if (g == 's') NEEDALL = 1; if (E > EM) EM = E; if (Dm > DM) DM = Dm; nv++; }
  P2[0] = 1; for (int i = 1; i < 126; i++) P2[i] = P2[i-1]*2;
  P3[0] = 1; for (int i = 1; i < 78; i++) P3[i] = P3[i-1]*3;
  YEX = E0; LX = malloc(sizeof(Nd) * NMAX); LY = malloc(sizeof(Nd) * NMAX);
  I U0 = ((I)1 << 34) + 987654321; int all = (1 << nv) - 1;
  size_t n = 1; Cyl *cur = malloc(sizeof(Cyl)); cur[0].r = FR; cur[0].fl = 0;
  printf("# world %d, pair (x, 3^%d x - %ld), x = %d mod 2^%d; open share per variant:", WD, E0, D0, FR, K0);
  for (int v = 0; v < nv; v++) printf(" %s", argv[7+v]); printf("\n");
  for (int k = K0; k <= KMAX; k++){
    long op[16]; memset(op, 0, sizeof op);
    for (size_t c = 0; c < n; c++){
      I x = (I)cur[c].r + P2[k]*U0;
      cur[c].fl = search(x, k, cur[c].fl, all);
      for (int v = 0; v < nv; v++) if (!(cur[c].fl & (1 << v))) op[v]++;
    }
    double tot = (double)((long)1 << (k - K0));
    printf("%d", k); for (int v = 0; v < nv; v++) printf(" %.5f", op[v]/tot); printf("  n="); for (int v = 0; v < nv; v++) printf(" %ld", op[v]); printf("\n"); fflush(stdout);
    if (k == KMAX) break;
    size_t m = 0; for (size_t c = 0; c < n; c++) if (cur[c].fl != all) m++;
    Cyl *nxp = malloc(sizeof(Cyl) * 2 * (m ? m : 1)); size_t q = 0;
    for (size_t c = 0; c < n; c++) if (cur[c].fl != all){ nxp[q].r = cur[c].r; nxp[q].fl = cur[c].fl; q++; nxp[q].r = cur[c].r + (1ULL << k); nxp[q].fl = cur[c].fl; q++; }
    free(cur); cur = nxp; n = q;
  }
  return 0;
}
