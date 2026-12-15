// pairforest.c  (Dingus110, 15 Dec 2026)  exact 2-adic case split for the pair (x, 3x), x = FR mod FM.
// Shortcut map T(n) = n/2 or (3n+1)/2.  Cylinder: x = r mod 2^k.  Leaves (affine identities on the cylinder):
//   M  : T^i x = T^i(3x), i <= k (then odd counts satisfy a = b+1).
//   Hs : straight smaller call x' in the family: T^p x' = T^i x, T^q(3x') = T^j(3x), s = i-p = j-q >= 1,
//        delta = a-a' = b-b' >= 0, 3^delta < 2^s (x' < x on the tail), i,j <= k, k-s >= K0 (x' stays in the family).
//   Hx : crossed smaller call: T^q(3x') = T^i x, T^p x' = T^j(3x), s = i-q = j-p >= 1,
//        delta = a-b'-1 = b+1-a' >= 0, 3^delta < 2^s.
//   mixed: same with delta < 0 (valid only on a 3-adic sub-progression of the cylinder); counted separately.
// Soundness of one representative: both sides of every equality are affine in u (x = rep + 2^k u) with equal
// slopes once the odd-count conditions hold, so equality at one u is equality for all u.
// usage: pairforest FM FR K0 KMAX [neg]      e.g. pairforest 8 5 3 18
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define KMAXX 40
static int FM, FR, K0, KMAX;
static I X[KMAXX+2], Y[KMAXX+2]; static int a[KMAXX+2], b[KMAXX+2];
static I pow2[128], pow3[80];
static I xrep; static int kk; static int found; // bitmask
static int li, lj, lp, ls, ld, lcls; static I lz; static int DBG; // last leaf info
static inline I T(I n, int *odd){ if (n & 1){ *odd = 1; return (3*n+1)/2; } *odd = 0; return n/2; }
static inline int md(I z, int m){ int r = (int)(z % m); if (r < 0) r += m; return r; }
static long hs_hist[64][64];

static void node(int i, I z, int p, int ap){
  int s = i - p;
  if (s >= 1 && kk - s >= K0){
    // straight candidate
    if (md(z, FM) == FR){
      int d = a[i] - ap; int ok = (d >= 0) ? (pow3[d] < pow2[s]) : 1; int bit = (d >= 0) ? 2 : 8;
      if (ok && !(found & bit)){
        I w = 3*z; int bq = 0;
        for (int q = 0; q + s <= kk; q++){
          int j = q + s;
          if (w == Y[j] && b[j] - bq == d){ found |= bit; if (bit==2){li=i;lj=j;lp=p;ls=s;ld=d;lcls=2;lz=z;} break; }
          int o; w = T(w, &o); bq += o;
        }
      }
    }
    // crossed candidate: z = 3x'
    if (md(z, 3) == 0 && md(z/3, FM) == FR){
      int d = a[i] - ap - 1; int ok = (d >= 0) ? (pow3[d] < pow2[s]) : 1; int bit = (d >= 0) ? 4 : 16;
      if (ok && !(found & bit)){
        I w = z/3; int aw = 0;
        for (int pp = 0; pp + s <= kk; pp++){
          int j = pp + s;
          if (w == Y[j] && b[j] + 1 - aw == d){ found |= bit; if (bit==4 && !(found&2)){li=i;lj=j;lp=pp;ls=s;ld=d;lcls=4;lz=z/3;} break; }
          int o; w = T(w, &o); aw += o;
        }
      }
    }
  }
  if (p + 1 > i - 1) return;
  int rem = i - 1 - (p + 1);
  I c1 = 2*z;
  // prune: best final value c*(2/3)^rem must be < ~x (3x for crossed): margin 8
  I ax = xrep < 0 ? -xrep : xrep;
  {
    I ac = c1 < 0 ? -c1 : c1;
    if (!(p == 0 && c1 == X[i-1]) && ac * pow2[rem] <= 8 * ax * pow3[rem]) node(i, c1, p+1, ap);
  }
  I t = 2*z - 1;
  if (md(t, 3) == 0){
    I c2 = t/3; I ac = c2 < 0 ? -c2 : c2;
    if (!(p == 0 && c2 == X[i-1]) && ac * pow2[rem] <= 8 * ax * pow3[rem]) node(i, c2, p+1, ap+1);
  }
}

static int search(I x, int k, int have){
  xrep = x; kk = k; found = have;
  X[0] = x; Y[0] = 3*x; a[0] = b[0] = 0;
  for (int i = 0; i < k; i++){ int o; X[i+1] = T(X[i], &o); a[i+1] = a[i] + o; Y[i+1] = T(Y[i], &o); b[i+1] = b[i] + o; }
  if (!(found & 1)) for (int i = 1; i <= k; i++) if (X[i] == Y[i] && a[i] == b[i] + 1){ found |= 1; break; }
  if ((found & 30) != 30) for (int i = 1; i <= k; i++) node(i, X[i], 0, 0);
  return found;
}


static int fateneg(I n){ // negative integers: -1, -5 or -17 (cycle reached); 0 if none within cap
  for (int c = 0; c < 100000; c++){ if (n == -1) return -1; if (n == -5) return -5; if (n == -17) return -17; int o; n = T(n, &o); }
  return 0;
}
static void negmode(long N, int K){
  I U = ((I)1 << 44) + 987654321;
  long tot = 0, agree = 0, dis = 0, viol = 0, m_ag = 0, h_ag = 0, o_ag = 0, h_dis = 0, o_dis = 0, hsmaller = 0, hpos = 0;
  long chainlen[64]; memset(chainlen, 0, sizeof chainlen); long chain_end_open = 0, chain_end_small = 0;
  for (long xv = -3; xv >= -N; xv -= 8){
    I x = xv; int fx = fateneg(x), fy = fateneg(3*x); tot++;
    int ag = (fx == fy); if (ag) agree++; else dis++;
    // leaf status
    int status = 0; I helper = 0;
    for (int k = K0; k <= K; k++){
      I r = ((x % pow2[k]) + pow2[k]) % pow2[k]; I rep = r + pow2[k]*U;
      int fl = search(rep, k, 0);
      if (fl & 1){ status = 1; break; }
      if (fl & 2){ status = 2; helper = lz + pow3[ld]*((x - rep)/pow2[ls]); break; }
    }
    if (status == 1){ if (!ag){ viol++; printf("VIOLATION M at x=%ld\n", xv); } else m_ag++; }
    else if (status == 2){
      if (md(helper, FM) != FR){ viol++; printf("VIOLATION family x=%ld\n", xv); }
      if (helper > 0){ hpos++; }
      else { int gx = fateneg(helper), gy = fateneg(3*helper); if (gx != fx || gy != fy){ viol++; printf("VIOLATION fates x=%ld helper=%lld\n", xv, (long long)helper); } }
      if (helper < 0 && -helper < -x) hsmaller++;
      if (ag) h_ag++; else h_dis++;
    } else { if (ag) o_ag++; else o_dis++; }
  }
  printf("negative x = %d mod %d, |x| <= %ld, leaves to depth %d: n=%ld agree %ld disagree %ld (%.4f)\n", FR, FM, N, K, tot, agree, dis, (double)dis/tot);
  printf("  agreeing: M-leaf %ld, Hs-leaf %ld, open %ld;  disagreeing: M-leaf 0, Hs-leaf %ld, open %ld\n", m_ag, h_ag, o_ag, h_dis, o_dis);
  printf("  Hs helpers: positive %ld, negative with |x'|<|x| %ld; violations %ld\n", hpos, hsmaller, viol);
  (void)chainlen; (void)chain_end_open; (void)chain_end_small;
}

typedef struct { unsigned long long r; unsigned char fl; } Cyl;

int main(int argc, char **argv){
  FM = atoi(argv[1]); FR = atoi(argv[2]); K0 = atoi(argv[3]); KMAX = atoi(argv[4]);
  int neg = argc > 5 && !strcmp(argv[5], "neg"); DBG = argc > 5 && !strcmp(argv[5], "dbg");
  pow2[0] = 1; for (int i = 1; i < 127; i++) pow2[i] = pow2[i-1]*2;
  pow3[0] = 1; for (int i = 1; i < 78; i++) pow3[i] = pow3[i-1]*3;
  if (argc > 6 && !strcmp(argv[5], "negpts")){ negmode(atol(argv[6]), KMAX); return 0; }
  I U0 = ((I)1 << 44) + 987654321; if (neg) U0 = -U0;
  size_t n = 1, cap = 1; Cyl *cur = malloc(sizeof(Cyl)); cur[0].r = FR % (1 << K0); cur[0].fl = 0;
  printf("# family x = %d mod %d, root depth %d. columns: k cylinders open(M) open(M+Hs) open(M+Hs+Hx) open(all incl mixed)\n", FR, FM, K0);
  for (int k = K0; k <= KMAX; k++){
    long o0 = 0, o1 = 0, o2 = 0, o3 = 0, tot = 0;
    for (size_t c = 0; c < n; c++){
      I x = (I)cur[c].r + pow2[k]*U0;
      if (FM % 3 == 0){ int t = 0; while (md(x, FM) != FR && t < 3){ x += pow2[k]; t++; } if (md(x, FM) != FR) { fprintf(stderr, "rep fail\n"); return 1; } }
      int had = cur[c].fl;
      int fl = (had & 1) ? had : search(x, k, had);
      if ((fl & 2) && !(had & 2) && !(fl & 1)){ hs_hist[ls][ld]++;
        if (DBG){ I x0 = lz - pow3[ld]*pow2[k-ls]*((x - (I)cur[c].r)/pow2[k]); printf("LEAF Hs r=%llu k=%d i=%d j=%d p=%d s=%d d=%d xp0=%lld\n", cur[c].r, k, li, lj, lp, ls, ld, (long long)x0); } }
      if ((fl & 4) && !(had & 4) && !(fl & 3) && lcls==4 && DBG){ I x0 = lz - pow3[ld]*pow2[k-ls]*((x - (I)cur[c].r)/pow2[k]); printf("LEAF Hx r=%llu k=%d i=%d j=%d p=%d s=%d d=%d xp0=%lld\n", cur[c].r, k, li, lj, lp, ls, ld, (long long)x0); }
      cur[c].fl = fl;
      if (!(fl & 1)) o0++;
      if (!(fl & 3)) o1++;
      if (!(fl & 7)) o2++;
      if (!(fl & 31)) o3++;
    }
    tot = (long)1 << (k - K0);
    printf("%d %ld %ld %ld %ld %ld   frac %.5f %.5f %.5f %.5f\n", k, tot, o0, o1, o2, o3, (double)o0/tot, (double)o1/tot, (double)o2/tot, (double)o3/tot);
    fflush(stdout);
    if (k == KMAX){
      // exit states of cylinders open in M+Hs+Hx: equal-clock state (e, D): Y_k = 3^e X_k - D
      typedef struct { int e; long long D; long cnt; } St; static St st[200000]; int ns = 0; long big = 0;
      for (size_t c = 0; c < n; c++) if (!(cur[c].fl & 7)){
        I x = (I)cur[c].r + pow2[k]*U0;
        if (FM % 3 == 0){ while (md(x, FM) != FR) x += pow2[k]; }
        I xx = x, yy = 3*x; int aa = 0, bb = 0;
        for (int i = 0; i < k; i++){ int o; xx = T(xx,&o); aa += o; yy = T(yy,&o); bb += o; }
        int e = 1 + bb - aa; I D;
        if (e >= 0) D = pow3[e]*xx - yy; else D = xx - pow3[-e]*yy; // e<0: X = 3^-e Y + D
        if (D > (I)1e17 || D < -(I)1e17){ big++; continue; }
        int f = -1; for (int t = 0; t < ns; t++) if (st[t].e == e && st[t].D == (long long)D){ f = t; break; }
        if (f < 0 && ns < 200000){ st[ns].e = e; st[ns].D = (long long)D; st[ns].cnt = 0; f = ns++; }
        if (f >= 0) st[f].cnt++;
      }
      printf("# exit states at depth %d of cylinders open in M+Hs+Hx: %d distinct (e,D), %ld with |D|>1e17\n", k, ns, big);
      long ehist[41]; memset(ehist, 0, sizeof ehist);
      for (int t = 0; t < ns; t++){ int e = st[t].e; if (e < -20) e = -20; if (e > 20) e = 20; ehist[e+20] += st[t].cnt; }
      printf("# e histogram:"); for (int e = -20; e <= 20; e++) if (ehist[e+20]) printf(" e=%d:%ld", e, ehist[e+20]); printf("\n");
      for (int rep = 0; rep < 12; rep++){ int best = -1; for (int t = 0; t < ns; t++) if (st[t].cnt > 0 && (best < 0 || st[t].cnt > st[best].cnt)) best = t; if (best < 0) break; printf("#   state e=%d D=%lld count=%ld\n", st[best].e, st[best].D, st[best].cnt); st[best].cnt = -st[best].cnt; }
      for (int d = 8; d <= 16 && d < k; d += 2){
        long *cnt = calloc((size_t)1 << d, sizeof(long));
        for (size_t c = 0; c < n; c++) if (!(cur[c].fl & 7)) cnt[cur[c].r & (((unsigned long long)1 << d) - 1)]++;
        long mn = -1, zeros = 0, tots = 0; for (long r = FR % 8; r < ((long)1 << d); r += 8){ tots++; if (cnt[r] == 0) zeros++; if (mn < 0 || cnt[r] < mn) mn = cnt[r]; }
        printf("# subtrees at depth %d: %ld cylinders, fully tiled (no open descendant at depth %d in M+Hs+Hx): %ld, min open descendants %ld of %ld\n", d, tots, k, zeros, mn, (long)1 << (k - d));
        free(cnt);
      }
      printf("# first-Hs leaf histogram (s,delta):"); for (int s = 0; s < 64; s++) for (int d = 0; d < 64; d++) if (hs_hist[s][d]) printf(" (%d,%d):%ld", s, d, hs_hist[s][d]); printf("\n");
      break;
    }
    // split: keep cylinders not closed by M
    size_t m = 0; for (size_t c = 0; c < n; c++) if (!(cur[c].fl & 1)) m++;
    Cyl *nx = malloc(sizeof(Cyl) * 2 * (m ? m : 1)); size_t q = 0;
    for (size_t c = 0; c < n; c++) if (!(cur[c].fl & 1)){ nx[q].r = cur[c].r; nx[q].fl = cur[c].fl; q++; nx[q].r = cur[c].r + (1ULL << k); nx[q].fl = cur[c].fl; q++; }
    free(cur); cur = nx; n = q; (void)cap;
  }
  return 0;
}
