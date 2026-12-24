// Input: number of forbidden graphs, each "n rows..." (rows are adjacency masks); then states "n rows...". For each state prints the minimal traps:
// "mask value forbidden-index y-position embedding...". An embedding lists the images of the vertices of the forbidden graph, -1 for the new vertex.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <map>
using namespace std; typedef unsigned u;
struct G { int n; vector<u> a; };
static bool rd(G& g) { if (scanf("%d", &g.n) != 1) return false; g.a.resize(g.n); for (auto& x : g.a) scanf("%u", &x); return true; }
struct Trap { u m, v; int f; vector<int> e; };
static map<pair<u, u>, Trap> best;
static void go(const G& H, const G& Q, int f, int t, const vector<int>& ord, size_t i, vector<int>& e, u used) {
    if (i == ord.size()) { u m = 0, v = 0; for (int q : ord) { m |= 1u << e[q]; if (Q.a[q] >> t & 1) v |= 1u << e[q]; } auto k = make_pair(m, v); if (!best.count(k)) best[k] = {m, v, f, e}; return; }
    int q = ord[i]; u cand = ((1u << H.n) - 1) & ~used;
    for (size_t j = 0; j < i; j++) { int p = ord[j]; cand &= (Q.a[q] >> p & 1) ? H.a[e[p]] : ~H.a[e[p]]; }
    while (cand) { int x = __builtin_ctz(cand); cand &= cand - 1; e[q] = x; go(H, Q, f, t, ord, i + 1, e, used | 1u << x); }
}
int main() {
    int nf; scanf("%d", &nf); vector<G> F(nf); for (auto& g : F) rd(g); G H;
    while (rd(H)) {
        best.clear();
        for (int f = 0; f < nf; f++) for (int t = 0; t < F[f].n; t++) if (F[f].n <= H.n + 1) {
            const G& Q = F[f]; vector<int> ord; u in = 0; // connected order where possible
            while ((int)ord.size() < Q.n - 1) { int b = -1, bc = -1; for (int q = 0; q < Q.n; q++) if (q != t && !(in >> q & 1)) { int c = __builtin_popcount(Q.a[q] & in); if (c > bc) { bc = c; b = q; } } ord.push_back(b); in |= 1u << b; }
            vector<int> e(Q.n, -1); go(H, Q, f, t, ord, 0, e, 0);
        }
        vector<Trap> T; for (auto& p : best) T.push_back(p.second); sort(T.begin(), T.end(), [](const Trap& a, const Trap& b) { int x = __builtin_popcount(a.m), y = __builtin_popcount(b.m); return x != y ? x < y : make_pair(a.m, a.v) < make_pair(b.m, b.v); });
        vector<Trap> R; for (auto& t : T) { bool d = false; for (auto& r : R) if ((t.m & r.m) == r.m && (t.v & r.m) == r.v) { d = true; break; } if (!d) R.push_back(t); }
        printf("%zu\n", R.size()); for (auto& t : R) { printf("%u %u %d", t.m, t.v, t.f); for (int x : t.e) printf(" %d", x); printf("\n"); } fflush(stdout);
    }
}
