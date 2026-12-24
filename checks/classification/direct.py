"""Direct search for all connected granular graphs with at most `top` vertices, without the theorem: python direct.py <top>

Granularity is hereditary for induced subgraphs, and every connected graph has a vertex whose removal keeps it connected. So the
candidates on n vertices come from the granular graphs on n - 1 vertices. They are tested with granular.py (ranks modulo a prime).
The result is compared with the classification. With --write the graphs that are not granular, but all of whose vertex-deleted
subgraphs are, are written to minimal.json, as input for the search in ../lean_gen (there with top = 10)."""
import itertools, json, os, sys, time, warnings; warnings.filterwarnings('ignore')
from multiprocessing import Pool
sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import networkx as nx
import granular
from graphs import Iso
from predict import members

def test(H): return granular.bad_weight(H) is None

def hereditary(H, good):
    for v in H:
        D = H.subgraph(set(H) - {v})
        if any(len(c) > 2 and good[len(c)].find(nx.Graph(D.subgraph(c))) is None for c in nx.connected_components(D)): return False
    return True

if __name__ == '__main__':
    top = int(sys.argv[1]); t = time.time(); good = {2: Iso()}; good[2].add(nx.path_graph(2)); minimal = []
    with Pool(4) as pool:
        for n in range(3, top + 1):
            cand = Iso()
            for K in good[n - 1]:
                for r in range(1, n):
                    for N in itertools.combinations(range(n - 1), r):
                        H = nx.Graph(K); H.add_edges_from((n - 1, v) for v in N)
                        if hereditary(H, good): cand.add(H)
            X = sorted(cand, key=lambda H: -H.number_of_edges()); good[n] = Iso(); bad = []
            for H, ok in zip(X, pool.imap(test, X)):
                if ok: good[n].add(H)
                else: bad.append(H)
            minimal += bad; Q, _ = members(n); same = len(Q) == len(good[n]) and all(Q.find(H) is not None for H in good[n])
            print(f'n = {n}: hereditary candidates {len(X)}, granular {len(good[n])}, minimal non-granular {len(bad)},', 'as in the theorem' if same else 'DIFFERENT FROM THE THEOREM', flush=True)
            print(f'[{time.time() - t:.0f}s]', file=sys.stderr, flush=True)
    if '--write' in sys.argv:
        minimal = [nx.convert_node_labels_to_integers(H, ordering='sorted') for H in minimal]
        rows = [[len(H), sorted(sorted(e) for e in H.edges())] for H in sorted(minimal, key=lambda H: (len(H), H.number_of_edges()))]
        with open('minimal.json', 'w', newline='\n') as f: f.write('[\n' + ',\n'.join(json.dumps(r, separators=(',', ':')) for r in rows) + '\n]\n')
