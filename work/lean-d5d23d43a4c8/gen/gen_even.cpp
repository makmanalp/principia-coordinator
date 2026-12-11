#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
typedef unsigned long long u64;
typedef long long i64;
static const u64 KCAP = 196609;
static const i64 FP = 1LL<<20, L3 = 1661954;       // L3 = round(2^20 * log2(3))
static u64 MG = 288, MR = 2592; static int GBITS = 5;
static const int LV = 18, QMAX = 22; static const i64 KEEP = 10*FP;
static const u64 INV3 = 0xAAAAAAAAAAAAAAABULL;
static u64 P3[41];
struct St { u128 a, s; i64 key; };                  // key = 2^20 * log2(s / S0), exact in the exponents of 2 and 3
struct Tmpl { char type; u64 bits; int len; int q; u64 rho; i64 Lmin; };
static vector<Tmpl> T;
static unordered_map<u64, vector<int>> HT;          // (rho, q) -> templates
static u64 inv2mod(u64 m){ return (m+1)/2; }
static int v3of(u128 s){ int r=0; while (s%3==0){ s/=3; r++; if(r>=40)break;} return r; }
static int v2of(u128 s){ int r=0; while ((s&1)==0){ s>>=1; r++; if(r>=120)break;} return r; }

static void build_templates(){
  u64 inv9 = INV3*INV3;
  for (int len = GBITS; len <= LV; ++len) {
    u64 mask = (1ULL<<len)-1, gm = (1ULL<<GBITS)-1;
    for (u64 w = 0; w < (1ULL<<len); ++w) {         // bit t of w is letter t of V: 1 = I, 0 = D
      u64 y = 0; int ni = 0;
      for (int t = 0; t < len; ++t) { if ((w>>t)&1) { y = (2*y - 1)*INV3; ni++; } else y = 2*y; }
      y &= mask;                                   // V(z) mod 2^len, the same for every z
      for (int ty = 0; ty < 2; ++ty) {
        u64 e; int g3; u64 tau;
        if (ty==0) { if ((y & gm) != (10 & gm)) continue; e = 9*y - 1; g3 = 2; tau = 1; }       // G: entry = 1 mod 9
        else       { if ((y & gm) != (89 & gm)) continue; e = (y+1)*inv9; g3 = 4; tau = 8; }   // R: entry = 8 mod 81
        e &= mask;
        if (ni + g3 > QMAX) continue;
        int ex = g3; u64 res = tau;                // pull the 3-adic condition back through V
        for (int t = len-1; t >= 0; --t) {
          if ((w>>t)&1) { ex++; res = (u64)((u128)(3*res+1) * inv2mod(P3[ex]) % P3[ex]); }
          else res = (u64)((u128)res * inv2mod(P3[ex]) % P3[ex]);
        }
        i64 cur = (i64)len*FP - (i64)ni*L3 + (ty==0 ? 2*L3 : -2*L3), mn = cur;
        u128 xx = e;                               // the first len steps of the exit depend on e mod 2^len only
        for (int t = 0; t < len; ++t) {
          if (xx & 1) { xx = (3*xx+1)/2; cur += L3 - FP; } else { xx >>= 1; cur -= FP; }
          if (cur < mn) mn = cur;
        }
        if (mn > KEEP) continue;
        Tmpl tp; tp.type = ty==0?'G':'R'; tp.bits = w; tp.len = len; tp.q = ex; tp.rho = res; tp.Lmin = mn;
        HT[res*64 + ex].push_back((int)T.size()); T.push_back(tp);
      }
    }
  }
}

struct Params { int maxGates; int nodeCap; i64 bu; int beam; i64 slack; };
static const Params LEVELS[2] = { {3, 3000, 10*FP, 12, 6*FP}, {4, 20000, 12*FP, 30, 8*FP} };
static Params PR;
static u128 A0, S0; static long replays; static const long REPLAYCAP = 200000;
static inline bool succ(const St&f){ return f.s <= S0 && f.a > 0 && f.a < A0; }
static inline void stepF(St &f, string &w){
  if (f.a & 1) { f.a = (3*f.a+1)/2; f.s = 3*(f.s/2); f.key += L3 - FP; w.push_back('O'); }
  else { f.a >>= 1; f.s >>= 1; f.key -= FP; w.push_back('H'); }
}
static bool runFwd(St f, string &w, i64 &mn){
  mn = f.key; int steps = 0;
  while (true) {
    if (succ(f)) return true;
    if (f.s & 1) break;
    stepF(f, w); if (f.key < mn) mn = f.key;
    if (++steps > 2000) break;
  }
  return false;
}
static bool applyTemplate(const Tmpl &tp, St z, string &w, St &ex){
  for (int t = 0; t < tp.len; ++t) {
    if ((tp.bits>>t)&1) {
      if (z.s % 3 != 0 || z.a % 3 != 2) return false;
      z.a = (2*z.a-1)/3; z.s = 2*(z.s/3); z.key += FP - L3; w.push_back('I');
    } else { z.a *= 2; z.s *= 2; z.key += FP; w.push_back('D'); }
  }
  if (tp.type=='G') {
    if (z.a % MG != 10 || z.s % MG != 0) return false;
    if (!(z.a < (u128)KCAP*A0) || !(z.s <= (u128)KCAP*S0)) return false;
    z.a = 9*z.a - 1; z.s *= 9; z.key += 2*L3; w.push_back('G');
  } else {
    if (z.a % MR != 89 || z.s % MR != 0) return false;
    u128 c = (z.a+1)/9, e = z.s/9;
    if (!(c < (u128)KCAP*A0) || !(e <= (u128)KCAP*S0)) return false;
    z.a = c; z.s = e; z.key -= 2*L3; w.push_back('R');
  }
  ex = z; return true;
}
struct Node { St f; string w; u64 seq; };
struct NodeCmp { bool operator()(const Node&a, const Node&b) const { return a.f.key != b.f.key ? a.f.key > b.f.key : a.seq > b.seq; } };
struct Cand { St f; string w; i64 score; };

static bool descend(St st, string w0, int gatesLeft, string &out){
  vector<pair<St,string>> pref;
  { St f = st; string w = w0; int steps = 0;
    while (true) {
      if (succ(f)) { out = w; return true; }
      pref.push_back({f,w});
      if (f.s & 1) break;
      stepF(f, w);
      if (++steps > 200) break;
    } }
  vector<Cand> cands;
  for (size_t m = 0; m < pref.size(); ++m) {
    const St &x = pref[m].first; const string &wx = pref[m].second;
    char back = 0;
    if (m > 0) back = (wx.back()=='O') ? 'I' : 'D';          // do not retrace the last forward step
    i64 lim = x.key + PR.bu;
    if (gatesLeft == 0) {
      if (lim > 4*FP) lim = 4*FP;
      if (x.key - (i64)v3of(x.s)*(L3-FP) > FP/64) continue;  // cannot return below S0 with the I's available
    }
    priority_queue<Node, vector<Node>, NodeCmp> pq; u64 seq = 0;
    pq.push({x, wx, seq++});
    int seen = 0; bool root = true;
    while (!pq.empty() && seen < PR.nodeCap) {
      Node nd = pq.top(); pq.pop(); ++seen;
      const St &z = nd.f;
      if (succ(z)) { out = nd.w; return true; }
      int p = v3of(z.s); if (p > QMAX) p = QMAX;
      if (gatesLeft > 0 && p >= 3) {
        u64 r = (u64)(z.a % P3[p]);
        for (int q = 3; q <= p; ++q) {
          auto it = HT.find((r % P3[q])*64 + q);
          if (it == HT.end()) continue;
          for (int id : it->second) {
            const Tmpl &tp = T[id];
            if (z.key + tp.Lmin > PR.slack) continue;
            if (replays++ > REPLAYCAP) goto done;
            string w = nd.w; St ex;
            if (!applyTemplate(tp, z, w, ex)) continue;
            string w2 = w; i64 mn;
            if (runFwd(ex, w2, mn)) { out = w2; return true; }
            cands.push_back({ex, w, mn});
          }
        }
      }
      if (!(root && back=='D') && z.key + FP <= lim) {
        Node c; c.f.a = 2*z.a; c.f.s = 2*z.s; c.f.key = z.key + FP; c.w = nd.w; c.w.push_back('D'); c.seq = seq++; pq.push(c);
      }
      if (!(root && back=='I') && z.s % 3 == 0 && z.a % 3 == 2) {
        Node c; c.f.a = (2*z.a-1)/3; c.f.s = 2*(z.s/3); c.f.key = z.key + FP - L3; c.w = nd.w; c.w.push_back('I'); c.seq = seq++; pq.push(c);
      }
      root = false;
    }
  }
  done:
  if (gatesLeft > 0 && !cands.empty()) {
    stable_sort(cands.begin(), cands.end(), [](const Cand&a, const Cand&b){ return a.score < b.score; });
    int used = 0; set<array<u64,4>> seenF;
    for (auto &c : cands) {
      array<u64,4> k = {(u64)(c.f.a>>64),(u64)c.f.a,(u64)(c.f.s>>64),(u64)c.f.s};
      if (!seenF.insert(k).second) continue;
      if (descend(c.f, c.w, gatesLeft-1, out)) return true;
      if (++used >= PR.beam) break;
    }
  }
  return false;
}
static bool solve(u128 a0, u128 s0, string &out){
  A0 = a0; S0 = s0;
  for (int lv = 0; lv < 2; ++lv) {
    PR = LEVELS[lv]; replays = 0;
    if (descend({a0, s0, 0}, "", PR.maxGates, out)) return true;
  }
  return false;
}
static string u128s(u128 x){ if(x==0) return "0"; string s; while(x){ s.push_back('0'+(int)(x%10)); x/=10;} reverse(s.begin(),s.end()); return s; }
static u128 parse128(const string&s){ u128 x=0; for(char c: s) if(isdigit(c)) x = x*10 + (c-'0'); return x; }
int main(int argc, char**argv){
  P3[0]=1; for(int i=1;i<=40;i++) P3[i]=P3[i-1]*3;
  if (argc > 1) MG = strtoull(argv[1], 0, 10);
  MR = 9*MG; GBITS = v2of(MG);
  int maxDepth = (argc > 2) ? atoi(argv[2]) : 12;
  build_templates();
  string rs, hs; long solved=0, open=0, total=0;
  while (cin >> rs >> hs) {
    ++total;
    vector<tuple<u128,u128,int>> stack; stack.push_back({parse128(rs), parse128(hs), 0});
    while (!stack.empty()) {
      auto [r,h,d] = stack.back(); stack.pop_back();
      string w;
      if (solve(4*r+3, 4*h, w)) { printf("%s\t%s\t%s\n", u128s(r).c_str(), u128s(h).c_str(), w.c_str()); ++solved; continue; }
      if (d >= maxDepth) { printf("OPEN\t%s\t%s\n", u128s(r).c_str(), u128s(h).c_str()); ++open; continue; }
      int pr = (v2of(4*h) < 2*v3of(4*h) + 1) ? 2 : 3;        // which prime to split the stride by
      for (int i = pr-1; i >= 0; --i) stack.push_back({r + h*(u128)i, h*(u128)pr, d+1});
    }
    fflush(stdout);
  }
  fprintf(stderr, "templates %zu, classes %ld, rows found %ld, open %ld\n", T.size(), total, solved, open);
  return 0;
}
