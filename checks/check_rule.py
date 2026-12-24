"""Compare granularity with the rule of Theorem 2: all vertices of degree >= 3 are pairwise at distance exactly 2.

usage: check_rule.py bones <largest distance>  |  check_rule.py trees <n> <part> <parts>"""
import itertools, sys, time
import networkx as nx
from granular import bad_weight
t = time.time(); mode = sys.argv[1]
def rule(T):
    b = [v for v in T if T.degree(v) >= 3]
    return all(nx.shortest_path_length(T, u, v) == 2 for u, v in itertools.combinations(b, 2))
if mode == 'bones':
    for d in range(1, int(sys.argv[2]) + 1):
        G = nx.path_graph(d + 1); G.add_edges_from([(0, 'a'), (0, 'b'), (d, 'c'), (d, 'e')])
        w = bad_weight(G); print('dog bone, branch distance', d, 'granular' if w is None else f'not granular: mu {w[0]} homology {w[1]}', round(time.time() - t, 1), flush=True)
else:
    n, part, parts = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); tot = good = 0; wrong = []
    for i, T in enumerate(nx.nonisomorphic_trees(n)):
        if i % parts != part or not rule(T): continue
        tot += 1
        if bad_weight(T) is None: good += 1
        else: wrong.append(sorted(T.edges()))
        if time.time() - t > 100: print('time limit at tree', i); break
    print(f'n={n} part {part}: trees that satisfy the rule {tot}, granular {good}, exceptions {wrong[:3]} [{time.time()-t:.0f}s]')
