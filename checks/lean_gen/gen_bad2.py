"""python gen_bad2.py find: the weights that are still missing; python gen_bad2.py write <outdir>: the Lean module."""
from gen_bad import *
from fractions import Fraction
def nullspace(rows, cols):
    """basis of {v : r v = 0 for all rows}, rows as dicts over Q"""
    piv = {}
    for r in rows:
        r = {k: Fraction(v) for k, v in r.items()}
        for c, q in piv.items():
            if c in r: f = r[c]; addto(r, q, -f)
        if r:
            c = min(r); f = r[c]; r = {k: v / f for k, v in r.items()}
            for q in piv.values():
                if c in q: addto(q, r, -q[c])
            piv[c] = r
    out = []
    for f in cols:
        if f not in piv: out.append({f: Fraction(1), **{c: -q[f] for c, q in piv.items() if f in q}})
    return out
def integral(v):
    l = 1
    for a in v.values(): l = lcm(l, a.denominator)
    return {k: int(a * l) for k, a in v.items()}
def cert(L, B, k):
    """cycle z and functional f in degree k"""
    b0 = [m for m in B if deg(L, m) == k]; b1 = [m for m in B if deg(L, m) == k + 1]
    T = defaultdict(dict)
    for m in b0:
        for t, c in d(L, m).items(): T[t][m] = c
    Z = nullspace(T.values(), b0); F = nullspace([d(L, m) for m in b1], b0); best = None
    for z in Z:
        for f in F:
            if sum(z.get(m, 0) * f.get(m, 0) for m in f) != 0 and (best is None or len(z) + len(f) < best[0]): best = (len(z) + len(f), z, f)
    return integral(best[1]), integral(best[2])
if __name__ == '__main__':
    forb = pickle.load(open('search_data.pkl', 'rb'))[0]; R = pickle.load(open('bad_weights.pkl', 'rb')); t0 = time.time()
    if sys.argv[1] == 'find':
        T = [(i, len(H), code(H)) for i, H in enumerate(forb) if i not in R]
        with mp.Pool(2) as pool:
            it = pool.imap_unordered(find, T, chunksize=1)
            while time.time() - t0 < 100:
                try: r = it.next(timeout=max(1, 100 - (time.time() - t0))); R[r[0]] = r; print(r)
                except (StopIteration, mp.TimeoutError): break
            pool.terminate()
        pickle.dump(R, open('bad_weights.pkl', 'wb')); print(len(R), 'of', len(forb))
    else:
        out = []; tot = 0
        for i in range(len(forb)):
            _, n, m, x, c, h, _ = R[i]; es = [(b, a) for a in range(n) for b in range(a) if m >> 16 * a + b & 1]
            L = [('E', b, a) for b, a in es] + [('V', v) for v in range(n)]; B = basis_at(L, x); w = []
            for k in sorted(h)[:2]:
                z, f = cert(L, B, k); w.append((k, z, f)); tot += len(z) + len(f)
            g = lambda v: '[' + ', '.join(f'({c}, {m})' for m, c in v.items()) + ']'
            out.append(f"⟨{n}, {m}, [{', '.join(map(str, es))}], {x}, {w[0][0]}, {w[1][0]},\n    {g(w[0][1])}, {g(w[0][2])},\n    {g(w[1][1])}, {g(w[1][2])}⟩")
        cuts = [0, 60, 75, len(out)]; head = 'import {}\n\n/-!\n# The forbidden graphs are not granular{}\n\nThis file was written by `checks/lean_gen/gen_bad2.py`.\n-/\n\nnamespace Granular\n\n'
        for p in range(3):
            with open(sys.argv[2] + f'/Forbidden{p + 1}.lean', 'w', encoding='utf-8', newline='\n') as fl:
                fl.write(head.format('Granular.NonGranular', f', part {p + 1}') + f"def bad{p + 1} : List BadCert := [\n  " + ',\n  '.join(out[cuts[p]:cuts[p + 1]]))
                fl.write(f"]\n\nset_option maxRecDepth 100000 in\ntheorem bad{p + 1}_ok : bad{p + 1}.all BadCert.ok = true := by decide +kernel\n\nend Granular\n")
        with open(sys.argv[2] + '/Forbidden.lean', 'w', encoding='utf-8', newline='\n') as fl:
            fl.write(head.format('Granular.Forbidden1\nimport Granular.Forbidden2\nimport Granular.Forbidden3\nimport Granular.SearchData', '') + '''set_option maxRecDepth 100000 in
theorem bad_forbidden : (bad1 ++ (bad2 ++ bad3)).map (fun b => (b.n, b.m)) = forbidden := by decide +kernel

/-- **The 86 forbidden graphs are not granular.** -/
theorem forbidden_not_gran (K : Type*) [Field K] [CharZero K] : ∀ q ∈ forbidden, ¬ Gr K (gph q.1 q.2) := by
  intro q hq
  rw [← bad_forbidden] at hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  refine b.sound ?_
  simp only [List.mem_append] at hb
  rcases hb with h | h | h
  exacts [List.all_eq_true.1 bad1_ok b h, List.all_eq_true.1 bad2_ok b h, List.all_eq_true.1 bad3_ok b h]

end Granular
''')
        print('graphs', len(out), 'terms', tot)
