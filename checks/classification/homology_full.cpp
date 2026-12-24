// Program B. Homology of the whole exterior algebra of a graph Lie algebra modulo a prime, for all weights, independent of program A.
// A monomial is a bit mask: bits 0..n-1 are the vertices, bits n..n+m-1 the edges. d = sum over e = uv of y_e i_u i_v, computed on masks.
// Input: lines "name;n;a-b,c-d,...". Output: for every graph the number of weights and those with homology in two degrees.
// It also checks d(d(x)) = 0 for every monomial.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
static u64 P;
static u64 power(u64 a, u64 e) { u64 r = 1; for (a %= P; e; e >>= 1, a = a * a % P) if (e & 1) r = r * a % P; return r; }
static int below(u32 x, int i) { return __builtin_popcount(x & ((1u << i) - 1)); }
struct Edge { int a, b; };
int main(int argc, char** argv) {
    P = strtoull(argv[1], 0, 10); string line;
    while (getline(cin, line)) {
        stringstream ss(line); string name, sn, se; getline(ss, name, ';'); getline(ss, sn, ';'); getline(ss, se, ';'); int n = stoi(sn);
        vector<Edge> E; { stringstream q(se); string t; while (getline(q, t, ',')) { size_t k = t.find('-'); E.push_back({stoi(t.substr(0, k)), stoi(t.substr(k + 1))}); } }
        int m = E.size(); u32 top = 1u << (n + m);
        auto diff = [&](u32 x) { // contraction by the vertex b, then by a, then multiplication by y_e from the left
            vector<pair<u32, int>> r;
            for (int j = 0; j < m; j++) {
                int a = E[j].a, b = E[j].b; if (!(x >> a & 1) || !(x >> b & 1) || (x >> (n + j) & 1)) continue;
                int s = below(x, b); u32 y = x ^ (1u << b); s += below(y, a); y ^= 1u << a; s += below(y, n + j); y |= 1u << (n + j); r.push_back({y, s & 1 ? -1 : 1});
            }
            return r; };
        map<vector<int>, map<int, vector<u32>>> W; // weight -> degree -> monomials
        for (u32 x = 0; x < top; x++) {
            vector<int> mu(n); for (int v = 0; v < n; v++) mu[v] = x >> v & 1;
            for (int j = 0; j < m; j++) if (x >> (n + j) & 1) { mu[E[j].a]++; mu[E[j].b]++; }
            W[mu][__builtin_popcount(x)].push_back(x);
            map<u32, int> dd; for (auto& p : diff(x)) for (auto& q : diff(p.first)) dd[q.first] += p.second * q.second;
            for (auto& p : dd) if (p.second) { printf("d^2 is not zero\n"); return 1; }
        }
        u64 total = 0, two = 0; string first; map<int, u64> betti;
        for (auto& w : W) {
            map<int, int> rk; // rank of d from degree k to degree k - 1, by sparse elimination
            for (auto& lv : w.second) {
                map<u32, map<u32, u64>> piv; int r = 0;
                for (u32 x : lv.second) {
                    map<u32, u64> row; for (auto& p : diff(x)) row[p.first] = p.second > 0 ? 1 : P - 1;
                    while (!row.empty()) {
                        u32 k = row.begin()->first; u64 c = row.begin()->second; auto it = piv.find(k);
                        if (it == piv.end()) { u64 i = power(c, P - 2); for (auto& t : row) t.second = t.second * i % P; piv[k] = row; r++; break; }
                        for (auto& t : it->second) { u64& z = row[t.first]; z = (z + (P - c) * t.second) % P; if (!z) row.erase(t.first); }
                    }
                }
                rk[lv.first] = r;
            }
            map<int, int> h; for (auto& lv : w.second) { int k = lv.first, q = (int)lv.second.size() - rk[k] - (rk.count(k + 1) ? rk[k + 1] : 0); if (q) { h[k] = q; total += q; betti[k] += q; } }
            if (h.size() > 1) { two++; if (first.empty()) { for (int c : w.first) first += to_string(c) + " "; for (auto& t : h) first += "| degree " + to_string(t.first) + ": " + to_string(t.second) + " "; } }
        }
        printf("%s;%zu;%llu;%llu;%s\n", name.c_str(), W.size(), (unsigned long long)two, (unsigned long long)total, first.c_str()); fflush(stdout);
    }
}
