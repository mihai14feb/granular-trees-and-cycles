"""Numerical test of Lemma 6 (splitting) and Lemma 7 (period three) of the paper, on random graphs, for every basic weight.

usage: check_lemmas.py <seed> <seconds>
A (splitting):  a degree-2 vertex of weight 2 may be replaced by two adjacent degree-2 vertices of weight 1.
B (period 3):   three consecutive degree-2 vertices of weight 1 may be contracted to a single edge.
Both should only shift the homology by a constant number of edges."""
import random, sys, time
import networkx as nx
from granular import weights
seed, limit = int(sys.argv[1]), float(sys.argv[2]); R = random.Random(seed); t = time.time()

def table(G): return {tuple(sorted(mu.items(), key=lambda q: str(q[0]))): h for mu, h in weights(G)}
def key(mu): return tuple(sorted(mu.items(), key=lambda q: str(q[0])))
def compare(G, H, small, big, name):
    """small, big: weights of the special vertices in G and in H; all the other vertices keep their weights."""
    TG, TH = table(G), table(H); shifts = set(); n = 0
    rest = {tuple(p for p in k if p[0] not in small) for k in TG if all(dict(k)[v] == q for v, q in small.items())}
    rest |= {tuple(p for p in k if p[0] not in big) for k in TH if all(dict(k)[v] == q for v, q in big.items())}
    for r in rest:
        g = TG.get(key({**dict(r), **small}), {}); h = TH.get(key({**dict(r), **big}), {}); n += 1
        if not g and not h: continue
        s = min(h, default=0) - min(g, default=0)
        assert g and h and {k + s: q for k, q in g.items()} == h, (name, list(G.edges()), r, g, h)
        shifts.add(s)
    return n, shifts

count = {'A': [0, 0, set()], 'B': [0, 0, set()]}
while time.time() - t < limit:
    n = R.randint(4, 6); G = nx.gnm_random_graph(n, R.randint(n - 1, min(n + 2, n * (n - 1) // 2)), seed=R.randrange(10 ** 9))
    if not nx.is_connected(G): continue
    two = [v for v in G if G.degree(v) == 2]
    if two:
        w = R.choice(two); a, b = G[w]; H = nx.Graph(G); H.remove_edge(w, b); H.add_edges_from([(w, 'w2'), ('w2', b)])
        c, s = compare(G, H, {w: 2}, {w: 1, 'w2': 1}, 'A'); count['A'][0] += 1; count['A'][1] += c; count['A'][2] |= s
    a, b = R.choice(list(G.edges())); H = nx.Graph(G); H.remove_edge(a, b); nx.add_path(H, [a, 'p', 'q', 'r', b])
    c, s = compare(G, H, {}, {'p': 1, 'q': 1, 'r': 1}, 'B'); count['B'][0] += 1; count['B'][1] += c; count['B'][2] |= s
for k, (g, c, s) in count.items(): print(f'seed {seed} lemma {dict(A='6 (splitting)', B='7 (period three)')[k]}: {g} graphs, {c} weights, no exception; edge shifts seen {sorted(s)}')
