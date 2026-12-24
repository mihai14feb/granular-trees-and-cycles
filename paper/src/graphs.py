"""Draws the 39 reduced graphs of Theorem 16: python graphs.py > graphs.svg"""
import math
import networkx as nx

def polygon(m, legs=(), ear=False, up=0.0):
    """The cycle 0, ..., m-1, legs[i] = vertex with a leg, and with ear=True a triangle on the edge 0 1."""
    G = nx.cycle_graph(m); r = 0.5 / math.sin(math.pi / m); a0 = math.pi / 2 + (math.pi / m if ear else 0) + up
    P = {i: (r * math.cos(a0 - 2 * math.pi * i / m), r * math.sin(a0 - 2 * math.pi * i / m)) for i in range(m)}
    if ear: G.add_edges_from([(0, 't'), (1, 't')]); P['t'] = (0, r * math.cos(math.pi / m) + 0.8)
    for v in set(legs):
        k = legs.count(v); x, y = P[v]; b = math.atan2(y, x)
        for i in range(k):
            c = b + (i - (k - 1) / 2) * 0.62; w = ('leg', v, i); G.add_edge(v, w); P[w] = (x + 0.72 * math.cos(c), y + 0.72 * math.sin(c))
    return G, P

def tower(m, legs=()): return polygon(m, legs, True)

def special():
    K, P = polygon(3, up=0); K.add_edges_from((3, i) for i in range(3)); P[3] = (0, 0)
    s = {i: (1.6 * x, 1.6 * y) for i, (x, y) in P.items()}; yield K, s
    K = K.copy(); s = dict(s); K.add_edge(0, 'l'); s['l'] = (0, s[0][1] + 0.72); yield K, s
    F = nx.path_graph(4); F.add_edges_from((4, i) for i in range(4)); b = [math.radians(d) for d in (180, 240, 300, 360)]
    Q = {i: (0.95 * math.cos(t), 0.95 * math.sin(t)) for i, t in enumerate(b)}; Q[4] = (0, 0); yield F, Q
    F = F.copy(); Q = dict(Q); F.add_edge(4, 'l'); Q['l'] = (0, 0.72); yield F, Q
    S, P = polygon(3); Q = {i: (-x * 0.95, -y * 0.95) for i, (x, y) in P.items()}
    for i in range(3): S.add_edges_from([(3 + i, i), (3 + i, (i + 1) % 3)]); Q[3 + i] = tuple(-2 * Q[(i + 2) % 3][j] for j in (0, 1))
    yield S, Q

def the_graphs():
    """(item of Theorem 16, graph, positions)"""
    L = [(2, *polygon(m, (0,) * r)) for m in (3, 4) for r in range(4)] + [(3, *polygon(m, (0, 2))) for m in (5, 6)]
    L += [(4, *polygon(4, (0,) * a + (2,) * b)) for a in (1, 2, 3) for b in range(1, a + 1)]
    L += [(5, *polygon(m, r)) for m, r in ((3, (0, 1)), (3, (0, 1, 2)), (4, (0, 1)), (4, (0, 1, 2)), (4, (0, 1, 2, 3)))]
    L += [(6, *polygon(6, r)) for r in ((0, 3), (0, 2, 4))] + [(7, *tower(m)) for m in (3, 4, 5)] + [(8, *tower(3, r)) for r in ((0,), (2,), (0, 2))]
    L += [(9, *tower(4, r)) for r in ((0,), (2,), (2, 3), (0, 2))] + [(10, *tower(5, (3,)))] + [(11, G, P) for G, P in special()]
    return L

def variable(G):
    """The edges that may be replaced by paths of any length: at a leaf, or on a path with three inner vertices of degree two."""
    if all(d == 2 for _, d in G.degree()): return set(map(frozenset, G.edges())) if len(G) == 4 else set()
    R = {frozenset(e) for e in G.edges() if min(G.degree(e[0]), G.degree(e[1])) == 1}
    for c in nx.connected_components(G.subgraph([v for v in G if G.degree(v) == 2])):
        if len(c) == 3: R |= {frozenset(e) for v in c for e in G.edges(v)}
    return R

if __name__ == '__main__':
    L = the_graphs(); assert len(L) == 39
    W, H, S, N = 100, 112, 22, 8; out = []
    for k, (item, G, P) in enumerate(L):
        cx, cy = (k % N + 0.5) * W, (k // N) * H + 48
        xs = [p[0] for p in P.values()]; ys = [p[1] for p in P.values()]; mx, my = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
        s = min(S, 76 / max(max(xs) - min(xs), max(ys) - min(ys)))
        q = {v: (cx + s * (x - mx), cy - s * (y - my)) for v, (x, y) in P.items()}; B = variable(G)
        for e in G.edges():
            (x, y), (z, w) = q[e[0]], q[e[1]]; b = frozenset(e) in B
            out.append(f'<line x1="{x:.1f}" y1="{y:.1f}" x2="{z:.1f}" y2="{w:.1f}" stroke="{"#2f6fbf" if b else "#222"}" stroke-width="{2.6 if b else 1.6}"/>')
        out += [f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.1" fill="#222"/>' for x, y in q.values()]
        out.append(f'<text x="{cx - 42:.1f}" y="{cy - 34:.1f}" font-family="New Computer Modern, serif" font-size="11" fill="#777">{item}</text>')
    print(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {N * W} {-(-len(L) // N) * H}"><rect width="100%" height="100%" fill="white"/>' + '\n'.join(out) + '</svg>')
