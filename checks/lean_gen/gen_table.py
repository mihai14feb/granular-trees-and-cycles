"""Writes the table of the granular graphs: python gen_table.py <outdir>."""
import sys, pickle
from gen_basis import *
OUT = sys.argv[1]
Es, C = pickle.load(open('basis_data.pkl', 'rb')); forb, base, trees, cyc, N0 = pickle.load(open('search_data.pkl', 'rb'))
def induced(H, m):
    """an embedding of the graph with the bits m, on len vertices"""
    n, m = m; Q = nx.Graph(); Q.add_nodes_from(range(n)); Q.add_edges_from((i, j) for i in range(n) for j in range(i) if m >> 16 * i + j & 1)
    for f in GraphMatcher(H, Q).subgraph_isomorphisms_iter():
        g = {b: a for a, b in f.items()}; return sum(g[v] << 4 * v for v in range(n))
def ent(E): return f"⟨{E['i']}, {E['n']}, {code(E['H'])}, {E['c']}, [{', '.join(map(str, E['es']))}], {E['ds']}, {E['r']}, [{', '.join(map(str, E['del']))}]⟩"
emb = []
for q in base:
    for E in sorted(Es, key=lambda E: E['n']):
        e = induced(E['H'], q) if E['n'] >= q[0] else None
        if e is not None: emb.append((E['i'], e)); break
    else: raise SystemExit(f'no entry for {q}')
with open(OUT + '/Basis.lean', 'w', encoding='utf-8', newline='\n') as f:
    f.write(''.join(f'import Granular.Basis{i}\n' for i in range(1, 9)) + 'import Granular.SearchData\n')
    f.write('''
/-!
# The reduced graphs are granular

This file was written by `checks/lean_gen/gen_table.py`.
-/

namespace Granular

/-- All graphs without isolated vertices that arise from the reduced graphs with legs of length one by deleting vertices. -/
def granTable : List Ent := [
  ''' + ',\n  '.join(ent(E) for E in Es[::-1]) + ''']

def allChunks : List Chunk := basis1 ++ (basis2 ++ (basis3 ++ (basis4 ++ (basis5 ++ (basis6 ++ (basis7 ++ basis8))))))

theorem allChunks_ok : ∀ c ∈ allChunks, c.ok = true := by
  intro c hc
  simp only [allChunks, List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h | h
  exacts [basis1_ok c h, basis2_ok c h, basis3_ok c h, basis4_ok c h, basis5_ok c h, basis6_ok c h, basis7_ok c h, basis8_ok c h]

set_option maxRecDepth 100000 in
theorem granTable_ok : tabOk granTable = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem granTable_covers : granTable.all (covers allChunks) = true := by decide +kernel

theorem granTable_gran (K : Type*) [Field K] [CharZero K] : ∀ E ∈ granTable, Gr K (gph E.n E.m) :=
  tab_sound allChunks_ok granTable_ok (List.all_eq_true.1 granTable_covers)

/-- Where the reduced graphs embed. -/
def baseEmb : List (ℕ × ℕ) := [''' + ', '.join(map(str, emb)) + ''']

/-- The graph `q` embeds into a graph of the table. -/
def inTable (q : ℕ × ℕ) : Bool :=
  baseEmb.any fun e => granTable.any fun E => Nat.beq E.i e.1 && (sym E.n E.m && Nat.blt 0 E.n && sym q.1 q.2 && sub q.1 q.2 E.n E.m e.2)

set_option maxRecDepth 100000 in
theorem base_in_table : baseGraphs.all inTable = true := by decide +kernel

/-- **The 39 reduced graphs are granular.** -/
theorem base_gran (K : Type*) [Field K] [CharZero K] : ∀ q ∈ baseGraphs, Gr K (gph q.1 q.2) := by
  intro q hq
  have := List.all_eq_true.1 base_in_table q hq
  simp only [inTable, List.any_eq_true, Bool.and_eq_true] at this
  obtain ⟨e, -, E, hE, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact (granTable_gran K E hE).sub h1 (Cx.blt_iff.1 h2) h3 h4

end Granular
''')
print('ok', len(emb))
