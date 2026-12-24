"""Other characteristics. A graph of the list is granular in characteristic p if and only if no weight piece of the graph or of an
induced subgraph has p-torsion in its integral homology."""
import itertools, sys, warnings; warnings.filterwarnings('ignore')
import networkx as nx
from multiprocessing import Pool
from graphs import *
from homology_exact import pieces, homology, primes
def tors(G):
    V, E, P = pieces(G); return sorted({p for mu, g in P.items() for v in homology(E, mu, g).values() for x in v[1] for p in primes(x)})
if __name__ == '__main__':
    S = Iso(); L = the_list(); sub = {}
    for k, G in L.items():
        for r in range(2, len(G) + 1):
            for X in itertools.combinations(G, r):
                H = G.subgraph(X)
                if nx.is_connected(H): S.add(H)
    X = list(S)
    with Pool(3) as pool: T = pool.map(tors, X, chunksize=4)
    D = Iso()
    for H, t in zip(X, T): D.add(H, tuple(t))
    print(len(X), 'connected induced subgraphs of the graphs in the list, torsion primes', sorted({p for t in T for p in t}))
    for p in (2, 3):
        m = [H for H, t in zip(X, T) if p in t and not any(p in D.find(H.subgraph(c)) for v in H for c in nx.connected_components(H.subgraph(set(H) - {v})) if len(c) > 1)]
        print(f'characteristic {p}: minimal graphs with torsion:', [('edges', sorted(tuple(sorted(e)) for e in nx.convert_node_labels_to_integers(H).edges())) for H in m])
        ok = [k for k, G in L.items() if not any(p in D.find(G.subgraph(c)) for r in range(2, len(G) + 1) for c in itertools.combinations(G, r) if nx.is_connected(G.subgraph(c)))]
        print(f'characteristic {p}: granular graphs of the list ({len(ok)}):', ok)
