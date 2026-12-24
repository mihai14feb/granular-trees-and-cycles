"""The list R of the classification, and the reduction rho.

A connected graph that contains a cycle but is not a cycle is called reduced if all pendant paths have length one and no four
consecutive vertices of degree two occur. rho shortens pendant paths to length one and longer runs of vertices of degree two to
three vertices. Such a graph is granular in characteristic zero if and only if rho(G) belongs to R. Together with C3 and C4 the 37
graphs in R are the 39 graphs in Theorem 16 of the paper."""
import networkx as nx

def cycle(m, leaves=()):
    """The cycle with m vertices, with leaves[i] leaves at the vertex i."""
    G = nx.cycle_graph(m); k = m
    for v, r in enumerate(leaves):
        for _ in range(r): G.add_edge(v, k); k += 1
    return G

def ear(m, leaves=None):
    """The cycle 0, ..., m-1 with a triangle on the edge 0 1 (new vertex 't'), and leaves at the given vertices."""
    G = nx.cycle_graph(m); G.add_edges_from([(0, 't'), (1, 't')])
    for v, r in (leaves or {}).items():
        for i in range(r): G.add_edge(v, f'l{v}{i}')
    return nx.convert_node_labels_to_integers(G)

def plus_leaf(G, v): G = G.copy(); G.add_edge(v, max(G) + 1); return G

def the_list():
    R = {}
    for m in (3, 4):
        for r in (1, 2, 3): R[f'C{m} with {r} leaves at a vertex'] = cycle(m, [r])
    for m in (5, 6): R[f'C{m} with leaves at distance 2'] = cycle(m, [1, 0, 1])
    for a in (1, 2, 3):
        for b in range(1, a + 1): R[f'C4 with {a} and {b} leaves at opposite vertices'] = cycle(4, [a, 0, b])
    R['C3 with leaves at 2 vertices'] = cycle(3, [1, 1]); R['C3 with leaves at 3 vertices'] = cycle(3, [1, 1, 1])
    R['C4 with leaves at 2 adjacent vertices'] = cycle(4, [1, 1]); R['C4 with leaves at 3 vertices'] = cycle(4, [1, 1, 1])
    R['C4 with leaves at 4 vertices'] = cycle(4, [1, 1, 1, 1]); R['C6 with leaves at opposite vertices'] = cycle(6, [1, 0, 0, 1])
    R['C6 with leaves at 3 alternate vertices'] = cycle(6, [1, 0, 1, 0, 1])
    for m in (3, 4, 5): R[f'C{m} with a triangle on an edge'] = ear(m)
    R['diamond with a leaf at a vertex of degree 3'] = ear(3, {0: 1}); R['diamond with a leaf at a vertex of degree 2'] = ear(3, {2: 1})
    R['diamond with leaves at 2 adjacent vertices of degrees 3, 2'] = ear(3, {0: 1, 2: 1})
    R['house with a leaf at a vertex of degree 3'] = ear(4, {0: 1}); R['house with a leaf at a bottom vertex'] = ear(4, {2: 1})
    R['house with leaves at both bottom vertices'] = ear(4, {2: 1, 3: 1}); R['house with leaves at opposite vertices of the square'] = ear(4, {0: 1, 2: 1})
    R['C5 with a triangle on an edge and a leaf at the opposite vertex'] = ear(5, {3: 1})
    R['K4'] = nx.complete_graph(4); R['K4 with a leaf'] = plus_leaf(nx.complete_graph(4), 0)
    fan = nx.path_graph(4); fan.add_edges_from((4, i) for i in range(4))
    R['fan on 5 vertices'] = fan; R['fan on 5 vertices with a leaf at the apex'] = plus_leaf(fan, 4)
    sun = nx.cycle_graph(3); sun.add_edges_from([(0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)]); R['3-sun'] = sun
    return R

def is_cycle(G): return len(G) > 2 and all(d == 2 for _, d in G.degree())
def is_tree(G): return G.number_of_edges() == len(G) - 1

def tree_granular(T):
    """Theorem 2 of the paper on trees and cycles, characteristic zero."""
    b = [v for v in T if T.degree(v) >= 3]
    return all(nx.shortest_path_length(T, u, v) == 2 for i, u in enumerate(b) for v in b[i + 1:])

def reduced(G):
    """For connected graphs with a cycle that are not cycles."""
    for v in G:
        if G.degree(v) == 1 and G.degree(next(iter(G[v]))) == 2: return False
    D = G.subgraph([v for v in G if G.degree(v) == 2])
    return all(len(c) <= 3 for c in nx.connected_components(D))

def rho(G):
    G = nx.Graph(G)
    while True:
        x = next((v for v in G if G.degree(v) == 1 and G.degree(next(iter(G[v]))) == 2), None)
        if x is None: break
        G.remove_node(x)
    while True:
        D = G.subgraph([v for v in G if G.degree(v) == 2])
        c = next((c for c in nx.connected_components(D) if len(c) > 3), None)
        if c is None: return G
        v = next(iter(c)); a, b = G[v]; G.remove_node(v); G.add_edge(a, b)

class Iso:
    """A set of graphs up to isomorphism."""
    def __init__(s): s.d = {}; s.n = 0
    def key(s, H): return nx.weisfeiler_lehman_graph_hash(H, iterations=3)
    def find(s, H, k=None): return next((x for Q, x in s.d.get(k or s.key(H), []) if nx.is_isomorphic(H, Q)), None)
    def add(s, H, x=True):
        k = s.key(H)
        if s.find(H, k) is not None: return False
        s.d.setdefault(k, []).append((nx.Graph(H), x)); s.n += 1; return True
    def __iter__(s): return (g for l in s.d.values() for g, _ in l)
    def __len__(s): return s.n
