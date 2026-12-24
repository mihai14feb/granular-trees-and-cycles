"""Granular graphs (Hanlon, Moon, Park, arXiv:2612.37901, Section 6).

For a graph G and a weight mu, the complex C^mu has one generator per edge set S with mu(v)-1 <= deg_S(v) <= mu(v) for
every vertex v. The generator is the wedge of x_v (deg_S(v) = mu(v)-1) and y_e (e in S). The boundary replaces x_u ^ x_v
by y_uv. G is granular if the homology of every C^mu is concentrated in one degree. Weights with mu(v) = 0 or deg(v)+1
reduce to G - v, so granularity is hereditary for induced subgraphs, and only basic weights 0 < mu(v) <= deg(v) are new.
Ranks are computed modulo a large prime, so this is a search tool and not a proof."""
import itertools, sys, time
import networkx as nx, numpy as np
P = 2 ** 31 - 1

def rank_mod(M):
    M = M % P; r = 0; rows, cols = M.shape
    for c in range(cols):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r + nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        M[r] = M[r] * pow(int(M[r, c]), P - 2, P) % P
        o = np.nonzero(M[:, c])[0]; o = o[o != r]
        M[o] = (M[o] - M[o, c][:, None] * M[r]) % P
        r += 1
        if r == rows: break
    return r

def weights(G):
    """Yield (mu, {number of edges: homology dimension}) for all basic weights with a nonempty complex."""
    V = list(G); ix = {v: i for i, v in enumerate(V)}; E = [(ix[a], ix[b]) for a, b in G.edges()]
    n, m = len(V), len(E); deg = [G.degree(v) for v in V]
    groups = {}
    for S in range(1 << m):
        d = [0] * n
        for j, (a, b) in enumerate(E):
            if S >> j & 1: d[a] += 1; d[b] += 1
        opts = [[q for q in (d[i], d[i] + 1) if 0 < q <= deg[i]] for i in range(n)]
        for mu in itertools.product(*opts): groups.setdefault(mu, []).append((S, sum((mu[i] - d[i]) << i for i in range(n))))
    for mu, st in groups.items():
        lev = {}
        for S, X in st: lev.setdefault(bin(S).count('1'), []).append((S, X))
        rk = {}
        for k in lev:
            if k + 1 not in lev: continue
            pos = {S: i for i, (S, X) in enumerate(lev[k + 1])}; M = np.zeros((len(lev[k]), len(lev[k + 1])), dtype=np.int64)
            for i, (S, X) in enumerate(lev[k]):
                for j, (a, b) in enumerate(E):
                    if X >> a & 1 and X >> b & 1 and not S >> j & 1:
                        w = X | S << n; s = bin(w & ((1 << a) - 1)).count('1'); w ^= 1 << a
                        s += bin(w & ((1 << b) - 1)).count('1'); w ^= 1 << b
                        s += bin(w & ((1 << (n + j)) - 1)).count('1')
                        M[i, pos[S | 1 << j]] = -1 if s % 2 else 1
            rk[k] = rank_mod(M)
        h = {k: len(lev[k]) - rk.get(k, 0) - rk.get(k - 1, 0) for k in lev}
        yield dict(zip(V, mu)), {k: q for k, q in h.items() if q}

def bad_weight(G):
    for mu, h in weights(G):
        if len(h) > 1: return mu, h
    return None

def describe(T):
    b = [v for v in T if T.degree(v) >= 3]
    return f"degrees {sorted((d for _, d in T.degree()), reverse=True)}, branch distances {sorted(nx.shortest_path_length(T, u, v) for u, v in itertools.combinations(b, 2))}, edges {sorted(tuple(sorted(e)) for e in T.edges())}"

if __name__ == '__main__':
    t = time.time(); mode, top = sys.argv[1], int(sys.argv[2])
    if mode == 'cycles':
        for n in range(3, top + 1):
            print('cycle', n, 'granular' if bad_weight(nx.cycle_graph(n)) is None else 'NOT GRANULAR', round(time.time() - t, 1), flush=True)
    else:
        good = {2: [nx.path_graph(2)]}
        for n in range(3, top + 1):
            src = nx.nonisomorphic_trees(n) if mode == 'trees' else (H for H in nx.graph_atlas_g() if len(H) == n and nx.is_connected(H))
            good[n] = []; minimal = []
            for H in src:
                hereditary = True
                for v in H:
                    K = H.subgraph(set(H) - {v})
                    for c in nx.connected_components(K):
                        if len(c) > 2 and not any(nx.is_isomorphic(K.subgraph(c), Q) for Q in good[len(c)] if Q.number_of_edges() == K.subgraph(c).number_of_edges()): hereditary = False; break
                    if not hereditary: break
                if not hereditary: continue
                w = bad_weight(H)
                if w is None: good[n].append(nx.Graph(H))
                else: minimal.append((nx.Graph(H), w))
            print(f"n={n}: granular {len(good[n])}, minimal non-granular {len(minimal)}  [{time.time()-t:.0f}s]", flush=True)
            for H in good[n]:
                if mode != 'trees' or sum(d >= 3 for _, d in H.degree()) > 1: print('   granular:', describe(H))
            for H, (mu, h) in minimal: print('   MINIMAL BAD:', describe(H), '| mu', mu, 'homology', h, flush=True)
