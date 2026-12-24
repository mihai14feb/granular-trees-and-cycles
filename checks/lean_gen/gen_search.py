"""Writes the table of the search as Lean data: python gen_search.py <outdir>. It reads states.pkl and writes search_data.pkl."""
import sys, pickle
from dtree import *
OUT = sys.argv[1]
def code(H): return sum(1 << (16 * i + j) for i in H for j in H[i])
def digits(e): return sum(x << (4 * i) for i, x in enumerate(e))
A, res = pickle.load(open('states.pkl', 'rb'))
key = lambda H: nx.weisfeiler_lehman_graph_hash(H, iterations=3)
def match(S, H):
    """(number, embedding) of the graph H in the dictionary S."""
    for i, Q in S.get(key(H), []):
        for m in GraphMatcher(H, Q).isomorphisms_iter(): return i, [{b: a for a, b in m.items()}[v] for v in range(len(Q))]
used = []            # numbers of the forbidden graphs that occur
trees = []           # (g, H, viol, tree), in the order of the table
cycno = {}
for g, (F, st) in res.items():
    off = g - 3
    for n in sorted(st, reverse=True):
        for H, v, ch, T in st[n]:
            H = nx.relabel_nodes(H, {i: i for i in H}); assert sorted(H) == list(range(n))
            t, k = tree(n, T, v, ch); trees.append((g, H, v, t, T))
            def walk(t):
                if t[0] == 'ask': walk(t[2]); walk(t[3])
                if t[0] == 'bad' and T[t[1]][2] >= off and T[t[1]][2] - off not in used: used.append(T[t[1]][2] - off)
            walk(t)
used.sort(); forb = [A[i] for i in used]; N0 = len(forb); state = {}; lines = []; base = []; cyc = {}
def lean(t, g, H, T, n):
    if t[0] == 'ask': return f"(.ask {t[1]} {lean(t[2], g, H, T, n)} {lean(t[3], g, H, T, n)})"
    if t[0] == 'none': return ".none"
    if t[0] == 'bad':
        f, e = T[t[1]][2], [n if x == -1 else x for x in T[t[1]][3:]]
        i = cyc[f + 3] if f < g - 3 else used.index(f - (g - 3)); return f"(.hit {i} {digits(e)})"
    i, e = match(state[g], add(H, t[1])); return f"(.hit {i} {digits(e)})"
for g, H, v, t, T in trees:
    n = len(H); no = N0 + len(lines); state.setdefault(g, {})
    if v is None: why = ".free"; base.append((n, code(H)))
    elif len(v) == 2: x, z = v; w = [y for y in H[z] if y != x][0]; why = f"(.leg {x} {z} {w})"
    else:
        a, b, c, d = v; o = [y for y in H[a] if y != b][0]; e = [y for y in H[d] if y != c][0]; why = f"(.run {o} {a} {b} {c} {d} {e})"
    lines.append(f"⟨{n}, {code(H)}, {why}, {lean(t, g, H, T, n)}⟩")
    state[g].setdefault(key(H), []).append((no, H))
    if g < 13 and n == g: cyc[g] = no
    if g == 13 and n == 12: cyc['path'] = no
pickle.dump((forb, base, trees, cyc, N0), open('search_data.pkl', 'wb'))
CH = 40; parts = [lines[i:i + CH] for i in range(0, len(lines), CH)]
head = "import Granular.Search\n\n/-!\n# {}\n\nThis file was written by `checks/lean_gen/gen_search.py`.\n-/\n\nnamespace Granular\n\n"
with open(OUT + '/SearchData.lean', 'w', encoding='utf-8', newline='\n') as f:
    f.write(head.format("The table of the search"))
    f.write("/-- The forbidden graphs. -/\ndef forbidden : List (ℕ × ℕ) := [\n  " + ",\n  ".join(f"({len(H)}, {code(H)})" for H in forb) + "]\n\n")
    f.write("/-- The graphs to which every granular connected graph with a cycle can be reduced. -/\ndef baseGraphs : List (ℕ × ℕ) := [\n  " + ",\n  ".join(f"({n}, {m})" for n, m in base) + "]\n\n")
    for i, p in enumerate(parts):
        f.write(f"/-- Part {i + 1} of the table. -/\ndef part{i + 1} : List Entry := [\n  " + ",\n  ".join(p) + "]\n\n")
    f.write("end Granular\n")
print('forbidden', N0, 'entries', len(lines), 'parts', len(parts), 'base', len(base), 'cycles', cyc)
