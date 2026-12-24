"""Number of connected granular graphs on n vertices according to the theorem."""
import itertools, sys, warnings, pickle; warnings.filterwarnings('ignore')
import networkx as nx
from graphs import *
def arcs3(H): D = H.subgraph([v for v in H if H.degree(v) == 2]); return [sorted(c) for c in nx.connected_components(D) if len(c) == 3]
def comps(total, k):
    if k == 0:
        if total == 0: yield ()
        return
    for i in range(total + 1):
        for r in comps(total - i, k - 1): yield (i,) + r
def members(n):
    S = Iso()
    for T in nx.nonisomorphic_trees(n):
        if tree_granular(T): S.add(T)
    t = len(S); S.add(nx.cycle_graph(n))
    for H in the_list().values():
        H = nx.convert_node_labels_to_integers(H); e = n - len(H)
        if e < 0: continue
        x = [v for v in H if H.degree(v) == 1]; a = arcs3(H)
        for c in comps(e, len(x) + len(a)):
            G = nx.Graph(H)
            for v, k in zip(x, c):
                for _ in range(k): w = max(G) + 1; G.add_edge(v, w); v = w
            for arc, k in zip(a, c[len(x):]):
                for _ in range(k): v = arc[0]; w = next(iter(G[v])); y = max(G) + 1; G.remove_edge(v, w); G.add_edges_from([(v, y), (y, w)])
            S.add(G)
    return S, t
if __name__ == '__main__':
    for n in range(3, int(sys.argv[1]) + 1): S, t = members(n); print(n, len(S), '(trees', t, ')', flush=True)
