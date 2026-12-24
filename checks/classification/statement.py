"""Compare the wording of Theorem 16 in the paper with the list R: all connected graphs on n vertices from the items 1-11."""
import itertools, sys, warnings; warnings.filterwarnings('ignore')
import networkx as nx
from graphs import *
from predict import members
def legs(G, places, lens):
    G = nx.Graph(G)
    for v, k in zip(places, lens):
        for i in range(k): w = ('leg', len(G)); G.add_edge(v, w); v = w
    return G
def parts(total, k):
    if k == 0:
        if total == 0: yield ()
        return
    for i in range(1, total + 1):
        for r in parts(total - i, k - 1): yield (i,) + r
def tri(m): G = nx.cycle_graph(m); G.add_edges_from([(0, 't'), (1, 't')]); return G
def statement(n):
    J = []  # core, places of the legs
    for m in range(3, n + 1):
        C = nx.cycle_graph(m)
        J += [(C, (0,) * r) for r in range(4)]                                                         # item 2
        if m >= 4: J.append((C, (0, 2)))                                                               # item 3
        J.append((tri(m), ()))                                                                         # item 7
    C4 = nx.cycle_graph(4); C6 = nx.cycle_graph(6)
    J += [(C4, (0,) * a + (2,) * b) for a in range(4) for b in range(4)]                               # item 4
    for C in (nx.cycle_graph(3), C4): J += [(C, X) for r in range(len(C) + 1) for X in itertools.combinations(C, r)]  # item 5
    J += [(C6, (0, 3)), (C6, (0, 2, 4))]                                                               # item 6
    J += [(tri(3), X) for X in ((0,), (2,), (0, 2))]                                                   # item 8
    J += [(tri(4), X) for X in ((0,), (2,), (2, 3), (0, 2))]                                           # item 9: e = 01, f = 23
    J.append((tri(5), (3,)))                                                                           # item 10
    K = nx.complete_graph(4); F = nx.path_graph(4); F.add_edges_from((4, i) for i in range(4)); S = the_list()['3-sun']
    J += [(K, ()), (K, (0,)), (F, ()), (F, (4,)), (S, ())]                                             # item 11
    A = Iso()
    for T in nx.nonisomorphic_trees(n):                                                                # item 1
        if tree_granular(T): A.add(T)
    for C, X in J:
        for l in parts(n - len(C), len(X)): A.add(nx.convert_node_labels_to_integers(legs(C, X, l)))
    return A
for n in range(3, 13):
    A = statement(n); B, _ = members(n); print(n, len(A), 'same as the list' if len(A) == len(B) and all(B.find(H) is not None for H in A) else 'DIFFERENT', flush=True)
