"""Completeness of the list by induction on the number of vertices (independent of the search in ../lean_gen).

Let G be a connected reduced graph with a cycle, not a cycle, all of whose proper connected induced subgraphs belong to the class
(trees of Theorem 2, cycles, graphs with rho in R). Case 1: G has a leaf. Case 2: G has no leaf, and a vertex of degree two that is not a
cut vertex. Case 3: G has no cut vertex and all degrees are at least three. In all other cases G has two end blocks without vertices of
degree two except for the cut vertex; these blocks are K4, so G contains one of the graphs `dumbbell(k)`, which are not granular.
Graphs outside the class whose vertex-deleted subgraphs all belong to the class are called critical and are written to critical.pkl."""
import itertools, pickle, warnings, time; warnings.filterwarnings('ignore')
import networkx as nx
from graphs import *
R = Iso()
for k, H in the_list().items(): assert reduced(H) and R.add(H, k), k
def member(H):
    if is_tree(H): return tree_granular(H)
    return is_cycle(H) or R.find(rho(H)) is not None
def arcs(H):
    D = H.subgraph([v for v in H if H.degree(v) == 2]); return [sorted(c) for c in nx.connected_components(D)]
def lengthen_arc(H, arc, k):
    """Give the run of vertices of degree two `arc` the length k >= len(arc)."""
    H = nx.Graph(H); v = arc[0]
    for _ in range(k - len(arc)): w = next(iter(H[v])); x = max(H) + 1; H.remove_edge(v, w); H.add_edges_from([(v, x), (x, w)])
    return H
def lengthen_leg(H, leaf, k):
    H = nx.Graph(H); v = leaf
    for _ in range(k - 1): x = max(H) + 1; H.add_edge(v, x); v = x
    return H
def leaves(H): return [v for v in H if H.degree(v) == 1]
def attach(L, N): G = nx.Graph(L); v = max(L) + 1; G.add_edges_from((v, a) for a in N); return G

cand = {1: Iso(), 2: Iso(), 3: Iso()}
int_ = lambda H: nx.convert_node_labels_to_integers(nx.Graph(H))
base = [int_(H) for H in R]
t = time.time()
# Case 1: G has a leaf v. L = G - v is reduced, or one arc has length 4..7, or one leg has length 2..5, or L is a cycle.
Ls = [nx.cycle_graph(m) for m in range(3, 9)]
for H in base:
    Ls.append(H)
    Ls += [lengthen_arc(H, a, k) for a in arcs(H) if len(a) == 3 for k in range(4, 8)]
    Ls += [lengthen_leg(H, x, k) for x in leaves(H) for k in range(2, 6)]
for L in Ls:
    for u in L:
        G = attach(L, [u])
        if reduced(G): cand[1].add(G)
# Case 2: all degrees are at least 2 and v is a vertex of degree 2 that is not a cut vertex. L has at most two leaves.
Ls = [nx.cycle_graph(m) for m in range(3, 13)]
for H in base:
    x = leaves(H)
    if len(x) > 2: continue
    long = [a for a in arcs(H) if len(a) == 3]; S = [H]
    S += [lengthen_arc(H, a, k) for a in long for k in range(4, 12)]
    S += [lengthen_arc(lengthen_arc(H, a, k), b, l) for a, b in itertools.combinations(long, 2) for k in range(4, 8) for l in range(4, 8)]
    for M in S:
        for ks in itertools.product(range(1, 7), repeat=len(x)):
            N = M
            for y, k in zip(x, ks): N = lengthen_leg(N, y, k)
            Ls.append(N)
for L in Ls:
    x = leaves(L)
    for a, b in itertools.combinations(L, 2):
        if all(y in (a, b) for y in x):
            G = attach(L, [a, b])
            if reduced(G): cand[2].add(G)
# Case 3: G is 2-connected and all degrees are at least 3. v is adjacent to all vertices of degree 2 of L, whose runs have length at most 4.
Ls = [nx.cycle_graph(m) for m in (3, 4, 5)]
for H in base:
    if leaves(H): continue
    long = [a for a in arcs(H) if len(a) == 3]
    for r in range(len(long) + 1):
        for sub in itertools.combinations(long, r):
            M = H
            for a in sub: M = lengthen_arc(M, a, 4)
            Ls.append(M)
for L in Ls:
    D = [v for v in L if L.degree(v) == 2]; O = [v for v in L if L.degree(v) > 2]
    for r in range(len(O) + 1):
        for N in itertools.combinations(O, r):
            if D or N:
                G = attach(L, D + list(N))
                if min(d for _, d in G.degree()) >= 3: cand[3].add(G)
crit = Iso(); all_ = Iso()
for c in cand:
    inside = excl = cr = 0
    for G in cand[c]:
        if member(G): inside += 1; continue
        if any(nx.is_connected(K) and not member(K) for v in G for K in [G.subgraph(set(G) - {v})]): excl += 1; continue
        cr += 1; crit.add(G)
    print(f"case {c}: candidates {len(cand[c])} (largest has {max(len(G) for G in cand[c])} vertices), in the class {inside}, not hereditary {excl}, critical {cr}", flush=True)
def dumbbell(k):
    """Two triangles whose nearest vertices are at distance k (k = 0: a common vertex)."""
    G = nx.path_graph(k + 1); G.add_edges_from([(0, 'a'), (0, 'b'), ('a', 'b'), (k, 'c'), (k, 'd'), ('c', 'd')]); return nx.convert_node_labels_to_integers(G)
for k in range(5):
    if crit.find(dumbbell(k)) is None: print('dumbbell', k, 'was not among the critical graphs; added'); crit.add(dumbbell(k))
C = sorted(crit, key=lambda G: (len(G), G.number_of_edges())); pickle.dump(C, open('critical.pkl', 'wb'))
from collections import Counter
print('critical graphs in total', len(C), 'by number of vertices', dict(Counter(len(G) for G in C)), f'[{time.time()-t:.0f}s]')
