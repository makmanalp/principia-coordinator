// pairbox.c (Dingus111, 15 Dec 2026). Exact 2-adic case split for ALL pair states of a box, one common order.
// State (e,D), e>=0: the pair (X, Y = 3^e X - D). Box: 0<=e<=EMAX, |D|<=DMAX, minus (0,D>=0) (swap symmetry:
// (e<0,D) is the pair (Y, 3^|e| Y + D) read from its smaller member). Rank of a pair = its smaller member (slope).
// Cylinder X = r mod 2^k, representative X = r + 2^k U. T = shortcut map.
// A relative of Z on the cylinder: Z' with T^p Z' = T^i Z as affine functions of u, lag s = i-p >= 1,
//   odd-count gap d = (odd steps of Z up to i) - (odd steps of Z' up to p); slope(Z') = slope(Z) * 3^d / 2^s.
//   Integrality on the whole cylinder: d >= 0 for X, e + d >= 0 for Y.
// Leaves:
//   M : T^i X = T^i Y (i<=k), or a common relative (callee state (0,0)).
//   F : both arms forward (p=q=0): callee (T^s X, T^s Y), in the box, smaller member's slope < slope(X).
//   S : straight: X' relative of X with 3^d1 < 2^s, Y' relative of Y at the same lag, 3^e' X' - Y' = D' in the box, some backward step.
//   C : crossed: A relative of Y with 3^(e+d2) < 2^s, B relative of X at the same lag, 3^e' A - B = D' in the box, some backward step.
// One representative decides (equal slopes are enforced by the d-check).
// usage: pairbox EMAX DMAX KMAX stateLo stateHi [dbgK]   (states indexed 0..n-1; prints per state per depth)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define KM 40
static int EMAX, DMAX, KMAX, DBGK = -1;
static I pow2[120], pow3[80];
static I X[KM+2], Y[KM+2]; static int a[KM+2], b[KM+2];
typedef struct { I v; short s, d, i, p; } Rel;
#define CAP (1<<22)
static Rel *RX, *RY; static int nX, nY; static long overflow, anomaly;
static I U0;
static inline I Tm(I n, int *o){ if (n & 1){ *o = 1; return (3*n+1)/2; } *o = 0; return n/2; }
static inline int md3(I z){ int r = (int)(z % 3); if (r < 0) r += 3; return r; }
static void back(I z, int i, int p, int odd, int maxodd, int cnt, I bound, Rel *out, int *n, const I *orb){
  if (p >= 1){ if (*n < CAP){ Rel *q = &out[(*n)++]; q->v = z; q->s = i-p; q->d = cnt-odd; q->i = i; q->p = p; } else overflow++; }
  if (p+1 > i-1) return;
  int rem = i-1-(p+1);
  I c1 = 2*z;
  if (!(p == 0 && c1 == orb[i-1]) && c1*pow2[rem] <= bound*pow3[rem]) back(c1, i, p+1, odd, maxodd, cnt, bound, out, n, orb);
  if (odd < maxodd){ I t = 2*z-1; if (md3(t) == 0){ I c2 = t/3;
    if (!(p == 0 && c2 == orb[i-1]) && c2*pow2[rem] <= bound*pow3[rem]) back(c2, i, p+1, odd+1, maxodd, cnt, bound, out, n, orb); } }
}
static int cmp(const void *A, const void *B){ const Rel *x = A, *y = B; if (x->s != y->s) return x->s < y->s ? -1 : 1; if (x->v != y->v) return x->v < y->v ? -1 : 1; return 0; }
static int lower(const Rel *R, int n, int s, I v){ int lo = 0, hi = n; while (lo < hi){ int m = (lo+hi)/2; if (R[m].s < s || (R[m].s == s && R[m].v < v)) lo = m+1; else hi = m; } return lo; }
enum { BM = 1, BF = 2, BS = 4, BC = 8, BGD = 16 };
typedef struct { int type, s, e2; long long D2; Rel x, y; } Leaf; static Leaf LF;
static int e_, k_; static long long D_;
static void setleaf(int type, int e2, I Dp, const Rel *x, const Rel *y){ LF.type = type; LF.s = x->s; LF.e2 = e2; LF.D2 = (long long)Dp; LF.x = *x; LF.y = *y; }
// probe: base rel (slope exponent of 3 relative to X-slope = be), partner list P; partner needs d == want
static int match(const Rel *base, int nb, const Rel *P, int np, int baseIsX, int have){
  int got = 0;
  for (int t = 0; t < nb; t++){ const Rel *r = &base[t];
    int be = baseIsX ? r->d : e_ + r->d;          // 3-exponent of base slope relative to X slope
    if (be < 0 || !(pow3[be] < pow2[r->s])) continue;
    for (int e2 = 0; e2 <= EMAX; e2++){
      I tv = pow3[e2]*r->v; int j = lower(P, np, r->s, tv - DMAX);
      for (; j < np && P[j].s == r->s && P[j].v <= tv + DMAX; j++){
        int pe = baseIsX ? e_ + P[j].d : P[j].d;  // 3-exponent of partner slope relative to X slope
        if (pe != be + e2){ anomaly++; continue; }
        I Dp = tv - P[j].v; int bit;
        if (e2 == 0 && Dp == 0) bit = BM; else if (r->p == 0 && P[j].p == 0) bit = BF; else bit = baseIsX ? BS : BC;
        if (!((have|got) & bit)){ got |= bit; if (baseIsX) setleaf(bit, e2, Dp, r, &P[j]); else setleaf(bit, e2, Dp, &P[j], r); }
        if (bit != BM && (got & (baseIsX ? BS : BC))) return got;   // enough
      }
    }
  }
  return got;
}
int main(int argc, char **argv){
  EMAX = atoi(argv[1]); DMAX = atoi(argv[2]); KMAX = atoi(argv[3]); int lo = atoi(argv[4]), hi = atoi(argv[5]); if (argc > 6) DBGK = atoi(argv[6]);
  pow2[0] = 1; for (int i = 1; i < 119; i++) pow2[i] = pow2[i-1]*2; pow3[0] = 1; for (int i = 1; i < 78; i++) pow3[i] = pow3[i-1]*3;
  U0 = ((I)1 << 44) + 987654321; if (getenv("NEGU")) U0 = -U0;
  RX = malloc(sizeof(Rel)*CAP); RY = malloc(sizeof(Rel)*CAP);
  int idx = -1;
  for (int e = 0; e <= EMAX; e++) for (int D = -DMAX; D <= DMAX; D++){
    if (e == 0 && D >= 0) continue; idx++; if (idx < lo || idx >= hi) continue;
    e_ = e; D_ = D;
    size_t n = 1; unsigned char *fl = calloc(1, 1);
    for (int k = 0; k <= KMAX; k++){ k_ = k;
      long cM = 0, cMF = 0, cMFS = 0, cAll = 0, nND = 0, openND = 0, openNoGD = 0, ndM = 0, ndF = 0, ndB = 0, searched = 0;
      for (size_t r = 0; r < n; r++){
        I x = (I)r + pow2[k]*U0; int f = fl[r];
        X[0] = x; Y[0] = pow3[e]*x - D; a[0] = b[0] = 0; int nd = 1;
        for (int i = 0; i < k; i++){ int o; X[i+1] = Tm(X[i], &o); a[i+1] = a[i]+o; Y[i+1] = Tm(Y[i], &o); b[i+1] = b[i]+o; if (pow3[a[i+1]] < pow2[i+1]) nd = 0; }
        if (!(f & BM)) for (int i = 0; i <= k; i++) if (X[i] == Y[i] && a[i] == e + b[i]){ f |= BM; break; }
        if (!(f & (BM|BF)) && k >= 1){ int s = k;  // only the new clock s = k can add a forward leaf
          int ex = a[s], ey = e + b[s]; int mn = ex < ey ? ex : ey, e2 = ex < ey ? ey-ex : ex-ey;
          if (pow3[mn] < pow2[s] && e2 <= EMAX){ I Dp = ex <= ey ? pow3[e2]*X[s] - Y[s] : pow3[e2]*Y[s] - X[s];
            if (Dp >= -DMAX && Dp <= DMAX){ if (e2 == 0 && Dp == 0) f |= BM; else { f |= BF;
              if (k <= DBGK) printf("L F e=%d D=%d k=%d r=%zu s=%d e2=%d D2=%lld base=%c\n", e, D, k, r, s, ex <= ey ? e2 : -e2, (long long)Dp, ex <= ey ? 'X' : 'Y'); } } } }
        if (!(f & (BM|BF|BS))){ searched++;
          I bound = 28*(x < 0 ? -x : x) + 64; nX = nY = 0;
          for (int s = 1; s <= k; s++){ Rel *q = &RX[nX++]; q->v = X[s]; q->s = s; q->d = a[s]; q->i = s; q->p = 0; q = &RY[nY++]; q->v = Y[s]; q->s = s; q->d = b[s]; q->i = s; q->p = 0; }
          if (U0 > 0) for (int i = 1; i <= k; i++){ back(X[i], i, 0, 0, a[i], a[i], bound, RX, &nX, X); back(Y[i], i, 0, 0, b[i]+e, b[i], bound, RY, &nY, Y); }
          else { fprintf(stderr, "negative representative not supported in tree mode\n"); return 1; }
          for (int t = 0; t < nX; t++) if (pow3[RX[t].d] < pow2[RX[t].s]){ f |= BGD; break; }
          qsort(RX, nX, sizeof(Rel), cmp); qsort(RY, nY, sizeof(Rel), cmp);
          int g = match(RX, nX, RY, nY, 1, f); 
          if ((g & (BM|BF|BS)) && k <= DBGK && !(f & (BM|BF|BS))){ I sx = pow3[LF.x.d]*pow2[k-LF.s], sy = pow3[e+LF.y.d]*pow2[k-LF.s];
            printf("L %c e=%d D=%d k=%d r=%zu s=%d e2=%d D2=%lld xi=%d xp=%d xd=%d X0=%lld yi=%d yp=%d yd=%d Y0=%lld\n", LF.type==BM?'M':LF.type==BF?'F':'S', e, D, k, r, LF.s, LF.e2, LF.D2,
              LF.x.i, LF.x.p, LF.x.d, (long long)(LF.x.v - sx*U0), LF.y.i, LF.y.p, LF.y.d, (long long)(LF.y.v - sy*U0)); }
          f |= g;
          if (!(f & (BM|BF|BS|BC))){ g = match(RY, nY, RX, nX, 0, f);
            if ((g & (BM|BF|BC)) && k <= DBGK){ I sx = pow3[LF.x.d]*pow2[k-LF.s], sy = pow3[e+LF.y.d]*pow2[k-LF.s];
              printf("L %c e=%d D=%d k=%d r=%zu s=%d e2=%d D2=%lld xi=%d xp=%d xd=%d X0=%lld yi=%d yp=%d yd=%d Y0=%lld\n", LF.type==BM?'m':LF.type==BF?'f':'C', e, D, k, r, LF.s, LF.e2, LF.D2,
                LF.x.i, LF.x.p, LF.x.d, (long long)(LF.x.v - sx*U0), LF.y.i, LF.y.p, LF.y.d, (long long)(LF.y.v - sy*U0)); }
            f |= g; }
        }
        fl[r] = f;
        int open = !(f & (BM|BF|BS|BC));
        if (!(f & BM)) cM++; if (!(f & (BM|BF))) cMF++; if (!(f & (BM|BF|BS))) cMFS++; if (open) cAll++;
        if (nd){ nND++; if (open) openND++; else if (f & BM) ndM++; else if (f & BF) ndF++; else ndB++; }
        if (open && !(f & BGD)) openNoGD++;
      }
      printf("S e=%d D=%d k=%d tot=%zu oM=%ld oMF=%ld oMFS=%ld open=%ld ND=%ld openND=%ld openNoGD=%ld ndM=%ld ndF=%ld ndB=%ld searched=%ld ovf=%ld anom=%ld\n", e, D, k, n, cM, cMF, cMFS, cAll, nND, openND, openNoGD, ndM, ndF, ndB, searched, overflow, anomaly);
      fflush(stdout);
      if (k == KMAX) break;
      unsigned char *nf = malloc(2*n); for (size_t r = 0; r < n; r++){ nf[r] = fl[r]; nf[r+n] = fl[r]; } free(fl); fl = nf; n *= 2;
    }
    free(fl);
  }
  return 0;
}
