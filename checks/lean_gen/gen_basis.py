"""Writes the granular graphs with their certificates as Lean data: python gen_basis.py <outdir> 8 [--keep].

The certificates are also written to basis_data.pkl. With --keep they are read from there, for example after improve.py."""
import sys, pickle, multiprocessing as mp
import warnings; warnings.filterwarnings('ignore')
from maximal import *
from tri import *

B16 = 65536
def rows(L):
    """The function `Cx.rows` of `Words.lean`."""
    def pos(i, w):
        ps = []
        for j in range(i, len(L)):
            if L[j] == ('V', w): return j, ps
            if L[j][0] != 'C': ps.append(j)
        return None
    R = []
    for i, l in enumerate(L):
        new = []
        if l[0] == 'C':
            a = pos(i + 1, l[1])
            if a: new = [[1 << i | 1 << a[0], 1 << a[0], a[1], [], 0]]
        if l[0] == 'E':
            a, b = pos(i + 1, l[2]), pos(i + 1, l[1])
            if a and b and a[0] != b[0]: new = [[1 << i | 1 << a[0] | 1 << b[0], 1 << a[0] | 1 << b[0], a[1], b[1], a[0]]]
        odd = [j for j in range(i) if L[j][0] != 'C'][::-1]
        for r in new:
            for j in odd: r[2] = [j] + r[2]
        R.append(new)
    return R
def counts(L):
    """The function `Cx.ct` of `Certs.lean`."""
    c = lambda i, w: sum(l[1:].count(w) for l in L[i + 1:])
    return [(lt(l), c(i, l[1]), c(i, l[2]) if l[0] == 'E' else 0) for i, l in enumerate(L)]
def toN(z): return 2 * z if z >= 0 else 2 * (-z - 1) + 1
def digs(l, b=B16):
    assert all(0 <= x < b for x in l), l
    return sum(x * b ** i for i, x in enumerate(l))
def lt(l): return '.' + l[0] + ' ' + ' '.join(map(str, l[1:]))
def code(H): return sum(1 << (16 * i + j) for i in H for j in H[i])
def entry(i, H, S):
    core, lv = core_of(H); H = nx.relabel_nodes(H, {v: j for j, v in enumerate(core + lv)}); n, c = len(H), len(core)
    root = [next(iter(H[x])) for x in range(c, n)]; es = sorted((min(e), max(e)) for e in H.edges() if max(e) < c); ds = [H.degree(v) for v in range(c)]
    L = [('C', r) for r in root] + [('E', a, b) for a, b in es] + [('V', v) for v in range(c)]
    return dict(i=i, H=H, n=n, c=c, es=es, ds=ds, r=sum(r << 4 * (c + j) for j, r in enumerate(root)), L=L)
def allW(ds):
    if not ds: return [0]
    return [16 * w + j + 1 for w in allW(ds[1:]) for j in range(ds[0])]
def certs(E):
    P = monos(E['L'], E['c']); out = []
    for x in allW(E['ds']):
        k, h = tri(E['L'], P.get(x, [])) if P.get(x) else (99, [])
        assert check_tri(E['L'], P.get(x, []), k, h)
        out.append((x, k, [digs([a, toN(Y[y]), y, len(Y) - 1] + [t for m, u in Y.items() if m != y for t in (toN(u), m)]) for a, y, Y in h], len(P.get(x, []))))
    return E['i'], out
if __name__ == '__main__':
    OUT, NM = sys.argv[1], int(sys.argv[2])
    S = closure(); Es = [entry(i, H, S) for i, H in enumerate([nx.Graph()] + S)]
    for E in Es:
        E['del'] = []
        for p in range(E['n']):
            D = E['H'].subgraph(set(E['H']) - {p}); D = D.subgraph([v for v in D if D.degree(v) > 0])
            for F in Es:
                if F['n'] == len(D) and F['H'].number_of_edges() == D.number_of_edges():
                    m = next(GraphMatcher(F['H'], D).isomorphisms_iter(), None) if F['n'] else {}
                    if m is not None: E['del'].append((F['i'], sum(m[v] << 4 * v for v in m))); break
            else: assert False
    print('entries', len(Es), 'longest word', max(len(E['L']) for E in Es))
    try: C = pickle.load(open('basis_data.pkl', 'rb'))[1] if '--keep' in sys.argv else None
    except OSError: C = None
    if C is None:
        with mp.Pool(3) as pool: C = dict(pool.map(certs, sorted(Es, key=lambda E: -len(E['L'])), chunksize=1))
    pickle.dump((Es, C), open('basis_data.pkl', 'wb'))
    # chunks of bounded cost
    chunks = []
    for E in Es:
        cur, cost = [], 0
        for w in C[E['i']]:
            q = 20 + w[3] + 3 * len(w[2])
            if cur and cost + q > 1500: chunks.append((cost, E, cur)); cur, cost = [], 0
            cur.append(w); cost += q
        chunks.append((cost, E, cur))
    tot = sum(c for c, _, _ in chunks); mods = [[] for _ in range(NM)]; acc = 0
    for c in chunks: mods[min(NM - 1, acc * NM // tot)].append(c); acc += c[0]
    head = "import Granular.Entries\n\n/-!\n# {}\n\nThis file was written by `checks/lean_gen/gen_basis.py`.\n-/\n\nnamespace Granular\n\n"
    names = []; no = 0
    for j, md in enumerate(mods):
        with open(OUT + f'/Basis{j + 1}.lean', 'w', encoding='utf-8', newline='\n') as f:
            f.write(head.format(f'Certificates for the granular graphs, part {j + 1}'))
            loc = []
            for cost, E, ws in md:
                no += 1; loc.append(f'chunk{no}'); R = [r for new in rows(E['L']) for r in new]
                f.write(f"def chunk{no} : Chunk := ⟨{E['i']}, [{', '.join(map(lt, E['L']))}],\n  [{', '.join('(%s, %d, %d)' % t for t in counts(E['L']))}],\n  [{', '.join('⟨%d, %d, %s, %s, %d⟩' % tuple(r) for r in R)}], [\n  ")
                f.write(',\n  '.join(f"({x}, {k}, [{', '.join(map(str, st))}])" for x, k, st, _ in ws) + ']⟩\n\n')
                f.write(f"set_option maxRecDepth 100000 in\ntheorem chunk{no}_ok : chunk{no}.ok = true := by decide +kernel\n\n")
            f.write(f"def basis{j + 1} : List Chunk := [{', '.join(loc)}]\n\ntheorem basis{j + 1}_ok : ∀ c ∈ basis{j + 1}, c.ok = true := by\n  simp only [basis{j + 1}, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n")
            f.write(f"  exact ⟨{', '.join(l + '_ok' for l in loc)}⟩\n\nend Granular\n")
    print('chunks', no)
