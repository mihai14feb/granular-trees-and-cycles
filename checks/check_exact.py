"""Exact check over the rational numbers that shares no code with granular.py.

The differential is computed from the Chevalley-Eilenberg formula d(m_1 ^ ... ^ m_r) = sum_{i<j} (-1)^(i+j-1) [m_i, m_j] ^ rest,
for all monomials and all weights (not only the basic ones), and ranks are computed by fraction-free elimination.

usage: check_exact.py trees <n>  |  cycles <n>  |  leaves <seed> <seconds>
trees:  every tree with n vertices is granular exactly when the rule of Theorem 2 holds
cycles: C_n is granular, with the degrees and dimensions of Theorem 1
leaves: Lemma 11 on random graphs: homology of a star joined to a vertex w, with all multiplicities"""
import itertools, math, random, sys, time
import networkx as nx

def rank(M):
    M = [r[:] for r in M if any(r)]; r = 0; prev = 1; cols = len(M[0]) if M else 0
    for c in range(cols):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]
        for i in range(r + 1, len(M)):
            M[i] = [(M[r][c] * x - M[i][c] * y) // prev for x, y in zip(M[i], M[r])]
        prev = M[r][c]; r += 1
        if r == len(M): break
    return r

def homology(G):
    """{weight: {degree: dimension}}, only nonzero dimensions, over the rational numbers."""
    V = list(G); E = [tuple(e) for e in G.edges()]; gens = V + E; pos = {g: i for i, g in enumerate(gens)}
    edge = {}
    for u, v in E: edge[u, v] = ((u, v), 1); edge[v, u] = ((u, v), -1)
    pieces = {}
    for k in range(len(gens) + 1):
        for m in itertools.combinations(range(len(gens)), k):
            w = dict.fromkeys(V, 0)
            for i in m:
                for v in ([gens[i]] if i < len(V) else gens[i]): w[v] += 1
            pieces.setdefault(tuple(w.values()), {}).setdefault(k, []).append(m)
    def d(m):
        out = {}
        for i, j in itertools.combinations(range(len(m)), 2):
            if m[j] >= len(V) or (gens[m[i]], gens[m[j]]) not in edge: continue
            e, s = edge[gens[m[i]], gens[m[j]]]; e = pos[e]; rest = m[:i] + m[i + 1:j] + m[j + 1:]
            if e in rest: continue
            q = sum(x < e for x in rest); t = tuple(sorted(rest + (e,)))
            out[t] = out.get(t, 0) + s * (-1) ** (i + j + 1 + q)          # indices i, j start at 0
        return out
    H = {}
    for w, P in pieces.items():
        rk = {}
        for k, ms in P.items():
            if k - 1 not in P: continue
            ix = {m: i for i, m in enumerate(P[k - 1])}; M = []
            for m in ms:
                row = [0] * len(ix)
                for t, c in d(m).items(): row[ix[t]] = c
                M.append(row)
            rk[k] = rank(M)
        h = {k: len(ms) - rk.get(k, 0) - rk.get(k + 1, 0) for k, ms in P.items()}
        assert all(q >= 0 for q in h.values()); H[w] = {k: q for k, q in h.items() if q}
    return H

def rule(T):
    big = [v for v in T if T.degree(v) >= 3]
    return all(nx.shortest_path_length(T, u, v) == 2 for u, v in itertools.combinations(big, 2))

if __name__ == '__main__':
    t0 = time.time(); mode = sys.argv[1]
    if mode == 'trees':
        n = int(sys.argv[2]); yes = no = 0
        for T in nx.nonisomorphic_trees(n):
            g = all(len(h) <= 1 for h in homology(T).values()); assert g == rule(T); yes += g; no += not g
        print(f'trees with {n} vertices: {yes} granular, {no} not granular, always as predicted')
    elif mode == 'cycles':
        n = int(sys.argv[2]); H = homology(nx.cycle_graph(n)); assert all(len(h) <= 1 for h in H.values())
        for w, h in H.items():
            N = sum(w)
            if set(w) <= {1, 2}: assert h == {N - (N + 1) // 3: 2 if N % 3 == 0 else 1}
        print(f'cycle with {n} vertices: {len(H)} weights, all concentrated, degrees and dimensions as in Theorem 1')
    else:
        R = random.Random(int(sys.argv[2])); limit = float(sys.argv[3]); graphs = checked = 0
        mult = lambda a, j: math.comb(a, j) - math.comb(a, j - 1) if j >= 1 else int(j == 0)   # strings of length a - 2j + 1
        while time.time() - t0 < limit:
            n = R.randint(1, 3); X = nx.gnp_random_graph(n, .7, seed=R.randrange(10 ** 9)); a = R.randint(0, 3)
            G = nx.Graph(X); G.add_node('u'); L = [f'l{i}' for i in range(a)]; G.add_edge('u', 0); G.add_edges_from(('u', l) for l in L)
            Xp = nx.Graph(X); Xp.add_edge(0, 'new'); HX, HG, HP = homology(X), homology(G), homology(Xp); V, W, U = list(X), list(G), list(Xp)
            for nu in itertools.product(range(0, 5), repeat=n):
                for m in range(0, a + 3):
                    w = dict(zip(V, nu)); w['u'] = m; w.update((l, 1) for l in L)
                    got = {k - a: q for k, q in HG.get(tuple(w[v] for v in W), {}).items()}; want = {}
                    def add(h, s, c):
                        for k, q in h.items():
                            if c > 0: want[k + s] = want.get(k + s, 0) + c * q
                    low = tuple(q - (i == 0) for i, q in enumerate(nu)); hX, hl = HX.get(nu, {}), HX.get(low, {})
                    if 2 * m <= a + 1:
                        if 2 * m <= a: add(hX, 0, mult(a, m))
                        add(hl, 1, mult(a, m - 1))
                    elif 2 * m == a + 2:
                        q = dict(zip(V, nu)); q['new'] = 1; add(HP.get(tuple(q[v] for v in U), {}), 0, mult(a, m - 1))
                    else:
                        if a + 1 - m >= 0: add(hX, 1, mult(a, a + 1 - m))
                        if 2 * m >= a + 4 and a + 2 - m >= 0: add(hl, 2, mult(a, a + 2 - m))
                    assert got == want, (list(G.edges()), w, got, want); checked += 1
            graphs += 1
        print(f'seed {sys.argv[2]}: Lemma 11 holds with multiplicities on {graphs} random graphs, {checked} weights')
