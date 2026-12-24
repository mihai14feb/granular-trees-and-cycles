"""Search for the reduced connected graphs with a cycle that contain no forbidden graph as an induced subgraph.

A state is a connected graph H, thought of as an induced subgraph of an unknown reduced graph G. If H is not reduced, G has a vertex
outside of H next to one of the vertices of a leg of length two or of a path with four inner vertices of degree two. If H is reduced,
then G = H or G has a vertex outside of H next to H. There is one search for each length g = 3, ..., 12 of the shortest cycle, and one
for a path with 12 vertices in a longer shortest cycle.

Before: g++ -O2 -o traps traps.cpp. The candidates for the forbidden graphs are in ../classification/minimal.json.
Usage: python search.py; it writes states.pkl."""
import itertools, json, pickle, subprocess, sys, time, warnings; warnings.filterwarnings('ignore')
sys.path.insert(1, '../classification')
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from graphs import *

def candidates():
    out = []
    for n, E in json.load(open('../classification/minimal.json')): H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(E); out.append(H)
    return out
def viol(H):
    """The violating sets: (leaf, neighbour of degree 2) or a run of four vertices of degree two that is not a 4-cycle."""
    r = []
    for x in H:
        if H.degree(x) == 1:
            z = next(iter(H[x]))
            if H.degree(z) == 2: r.append((x, z))
    for p1 in H:
        if H.degree(p1) == 2:
            for p2 in H[p1]:
                if H.degree(p2) == 2:
                    for p3 in H[p2]:
                        if p3 != p1 and H.degree(p3) == 2:
                            for p4 in H[p3]:
                                if p4 not in (p1, p2) and H.degree(p4) == 2 and not H.has_edge(p1, p4) and p1 < p4: r.append((p1, p2, p3, p4))
    return r
def add(H, N): G = H.copy(); y = len(H); G.add_edges_from((y, i) for i in range(y) if N >> i & 1); return G
def rows(H): return [sum(1 << j for j in H[i]) for i in range(len(H))]
def ptraps(Hs, F):
    """For each graph H all minimal pairs (mask, value): a new vertex whose neighbourhood N has N & mask = value completes a graph of F."""
    inp = f"{len(F)}\n" + '\n'.join(' '.join(map(str, [len(Q)] + rows(Q))) for Q in F) + '\n' + '\n'.join(' '.join(map(str, [len(H)] + rows(H))) for H in Hs) + '\n'
    out = subprocess.run(['./traps'], input=inp, capture_output=True, text=True).stdout.split('\n'); i = 0; R = []
    for H in Hs:
        k = int(out[i]); i += 1; R.append([tuple(map(int, l.split())) for l in out[i:i + k]]); i += k
    return R
def run(H0, F, maxn=16):
    level = {len(H0): Iso()}; level[len(H0)].add(H0); st = {}
    while level:
        n = min(level); S = list(level.pop(n))
        for H, T in zip(S, ptraps(S, F)):
            v = viol(H); ch = [N for N in range(1, 1 << n) if not any(N & t[0] == t[1] for t in T)]; best = None
            if v:
                key = lambda s: (sum(1 for N in ch if any(N >> i & 1 for i in s)), len(s)); best = min(v, key=key); ch = [N for N in ch if any(N >> i & 1 for i in best)]
            st.setdefault(n, []).append((H, best, ch, T))
            for N in ch: level.setdefault(n + 1, Iso()).add(add(H, N))
        if n >= maxn: break
    return st
if __name__ == '__main__':
    A = candidates(); cyc = {g: nx.cycle_graph(g) for g in range(3, 13)}; res = {}; tot = 0
    for g in list(range(3, 13)) + [13]:
        F = [cyc[i] for i in range(3, g)] + A; st = run(cyc[g] if g < 13 else nx.path_graph(12), F); res[g] = (F, st); c = sum(map(len, st.values())); tot += c
        print('g', g, 'states', c, 'by size', {n: len(s) for n, s in st.items()}, 'children', sum(len(ch) for s in st.values() for _, _, ch, _ in s), 'open at the end', sum(len(ch) for _, _, ch, _ in st[max(st)]), flush=True)
    print('total', tot); pickle.dump((A, res), open('states.pkl', 'wb'))
