"""The maximal reduced granular graphs, and all graphs without isolated vertices that arise from them by deleting vertices."""
import sys
sys.path.insert(1, '../classification')
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from graphs import *
def cyc(m, roots):
    G = nx.cycle_graph(m); n = m
    for r in roots: G.add_edge(r, n); n += 1
    return G
def T(m, roots):
    G = nx.cycle_graph(m); G.add_edges_from([(m,0),(m,1)]); n = m+1
    for r in roots: G.add_edge(r, n); n += 1
    return G
K4 = nx.complete_graph(4); K4.add_edge(0,4)
fan = nx.path_graph(4); fan.add_edges_from((4,i) for i in range(4)); fan.add_edge(4,5)
sun = nx.cycle_graph(6); sun.add_edges_from([(0,2),(2,4),(4,0)])
MX = {'C3[000]':cyc(3,[0]*3),'C4[000222]':cyc(4,[0,0,0,2,2,2]),'C5[02]':cyc(5,[0,2]),'C3[012]':cyc(3,[0,1,2]),'C4[0123]':cyc(4,range(4)),'C6[024]':cyc(6,[0,2,4]),'C6[03]':cyc(6,[0,3]),'T3[02]':T(3,[0,2]),'T4[23]':T(4,[2,3]),'T4[02]':T(4,[0,2]),'T5[3]':T(5,[3]),'K4[0]':K4,'fan':fan,'sun':sun}
def closure():
    S = Iso(); todo = list(MX.values())
    while todo:
        G = todo.pop(); G = nx.convert_node_labels_to_integers(G.subgraph([v for v in G if G.degree(v) > 0]))
        if len(G) and S.find(G) is None:
            S.add(G); todo += [G.subgraph(set(G) - {v}) for v in G]
    return sorted(S, key=lambda H: (len(H), H.number_of_edges()))
def core_of(H):
    lv = []
    for x in H:
        if H.degree(x) == 1:
            z = next(iter(H[x]))
            if z not in lv: lv.append(x)
    return [x for x in H if x not in lv], lv
