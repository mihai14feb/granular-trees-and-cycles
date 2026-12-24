"""Write lean/Granular/ListData.lean: the items 2 to 11 of Theorem 16 as schemes (a core with legs and arcs), with certificates.

`fams`: for each item the scheme, the least lengths of the threads, and for all small lengths an isomorphism with one of the 39 graphs.
`pats`: the same schemes, where some of the legs have length zero, such that each graph with a cycle in the list occurs in one way.
`baseCerts`: for each of the 39 graphs an isomorphism with a graph of `pats`. Lean checks everything."""
import itertools, os, re, sys
import networkx as nx
LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean', 'Granular')
s = open(os.path.join(LEAN, 'SearchData.lean'), encoding='utf-8').read(); i = s.index('def baseGraphs ')
base = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', s[i:s.find('\n\n', i)])]
def graph(n, m): G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((a, b) for a in range(n) for b in range(n) if m >> (16 * a + b) & 1); return G
BASE = [(q, graph(*q)) for q in base]; assert len(BASE) == 39

LEG = 99
def cyc(m): return [(a, (a + 1) % m) for a in range(m)]
def tri(m): return cyc(m) + [(0, m), (1, m)]
# name: (number of vertices of the core, edges, threads (start, end), least lengths, patterns)
F = {
    'cycleLegs': (1, [], [(0, 0)] + [(0, LEG)] * 3, [2, 0, 0, 0], [[2, 0, 0, 0], [2, 1, 0, 0], [2, 1, 1, 0], [2, 1, 1, 1]]),
    'cycleTwo': (3, [(0, 1), (1, 2)], [(2, 0), (0, LEG), (2, LEG)], [1, 1, 1], [[1, 1, 1]]),
    'squareOpposite': (4, cyc(4), [(0, LEG)] * 3 + [(2, LEG)] * 3, [0] * 6,
        [[1] * a + [0] * (3 - a) + [1] * b + [0] * (3 - b) for a, b in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3))]),
    'triangleLegs': (3, cyc(3), [(0, LEG), (1, LEG), (2, LEG)], [0] * 3, [[1, 1, 0], [1, 1, 1]]),
    'squareLegs': (4, cyc(4), [(a, LEG) for a in range(4)], [0] * 4, [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]]),
    'hexagonTwo': (6, cyc(6), [(0, LEG), (3, LEG)], [1, 1], [[1, 1]]),
    'hexagonThree': (6, cyc(6), [(0, LEG), (2, LEG), (4, LEG)], [1] * 3, [[1] * 3]),
    'cycleTriangle': (3, [(0, 1), (0, 2), (1, 2)], [(1, 0)], [1], [[1]]),
    'diamondLegs': (4, tri(3), [(0, LEG), (2, LEG)], [0, 0], [[1, 0], [0, 1], [1, 1]]),
    'houseBottom': (5, tri(4), [(2, LEG), (3, LEG)], [0, 0], [[1, 0], [1, 1]]),
    'houseOpposite': (5, tri(4), [(0, LEG), (2, LEG)], [0, 0], [[1, 0], [1, 1]]),
    'pentagonTriangle': (6, tri(5), [(3, LEG)], [1], [[1]]),
    'completeLeg': (4, [(a, b) for a in range(4) for b in range(a)], [(0, LEG)], [0], [[0], [1]]),
    'fanLeg': (5, [(0, 1), (1, 2), (2, 3)] + [(a, 4) for a in range(4)], [(4, LEG)], [0], [[0], [1]]),
    'threeTriangles': (6, [(0, 1), (0, 2), (1, 2)] + [(a, 3 + b) for a in range(3) for b in range(3) if a != b], [], [], [[]]),
}
def realize(name, l):
    w, E, T, *_ = F[name]; G = nx.Graph(); G.add_nodes_from((0, u) for u in range(w)); G.add_edges_from(((0, a), (0, b)) for a, b in E)
    for i, ((a, b), k) in enumerate(zip(T, l), 1):
        p = (0, a)
        for j in range(k): G.add_edge(p, (i, j)); p = (i, j)
        if b < w: assert k; G.add_edge(p, (0, b))
    return G
def iso(name, l):
    """The base graph and the list of the names of its vertices."""
    G = realize(name, l)
    for q, B in BASE:
        if len(B) == len(G):
            m = nx.isomorphism.GraphMatcher(B, G)
            if m.is_isomorphic(): return q, [m.mapping[a] for a in range(q[0])]
    raise ValueError((name, l))
pair = lambda p: f'({p[0]}, {p[1]})'
lst = lambda L: '[' + ', '.join(map(str, L)) + ']'
names = lambda N: '[' + ', '.join(map(pair, N)) + ']'
out = ['import Granular.SchemeFam', '', '/-!', '# The items 2 to 11 of Theorem 16 as schemes', '',
    'This file was written by `checks/lean_gen/gen_list.py`. Lean checks all the data in `ListCheck.lean`.', '-/', '', 'namespace Granular', '']
fams = []; pats = []; total = 0
for name, (w, E, T, least, P) in F.items():
    m = sum(1 << (16 * a + b) | 1 << (16 * b + a) for a, b in E)
    out += [f'def {name} : Sch := ⟨{w}, {m}, {names([(0, 0)] + T)}⟩', '']
    C = []
    for l in itertools.product(*[range(lo, (3 if b < w else 1) + 1) for lo, (_, b) in zip(least, T)]):
        q, N = iso(name, l); C.append(f'  ({lst([w, *l])}, {pair(q)}, {names(N)})')
    total += len(C)
    out += [f'def {name}Certs : List (List ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) := [', ',\n'.join(C) + ']', '']
    out += [f'def {name}Fam : Fam := ⟨{name}, {lst([w] + least)}, {name}Certs⟩', '']
    fams.append(f'  {name}Fam'); pats += [(name, p) for p in P]
out += ['/-- The items: the scheme, the least lengths, and the certificates for the small lengths. -/', 'def fams : List Fam := [', ',\n'.join(fams) + ']', '']
out += ['/-- The same graphs, where each graph occurs only once. -/', 'def pats : List (Sch × List ℕ) := [', ',\n'.join(f'  ({n}, {lst([F[n][0]] + p)})' for n, p in pats) + ']', '']
B = []
for q, _ in BASE:
    hits = []
    for n, p in pats:
        w, E, T, *_ = F[n]
        for l in itertools.product(*[range(lo, (3 if b < w else min(lo, 1)) + 1) for lo, (_, b) in zip(p, T)]):
            r, N = iso(n, l)
            if r == q: hits.append((n, p, l, N))
    assert len(hits) == 1, (q, len(hits)); n, p, l, N = hits[0]
    B.append(f'  ({pair(q)}, ({n}, {lst([F[n][0]] + p)}), {lst([F[n][0], *l])}, {names(N)})')
out += ['/-- For each of the 39 graphs a graph in `pats`, with an isomorphism. -/', 'def baseCerts : List ((ℕ × ℕ) × (Sch × List ℕ) × List ℕ × List (ℕ × ℕ)) := [', ',\n'.join(B) + ']', '', 'end Granular', '']
open(os.path.join(sys.argv[1], 'ListData.lean'), 'w', encoding='utf-8', newline='\n').write('\n'.join(out))
print(len(F), 'schemes', len(pats), 'patterns', total, 'certificates', len(B), 'base graphs')
