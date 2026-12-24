# Checks

None of these programs is part of the proofs; Lean does not trust them.

- The scripts in this folder belong to the results on trees, cycles and the Nicolai model.
- `classification/` contains independent checks of the classification of all granular graphs (Theorem 16).
- `lean_gen/` contains the programs that found the certificates and the decision trees in `lean/Granular/`.

The recorded output is in `../results/`. Python needs numpy and networkx; `classification/homology_exact.py` and `charp.py` also need
python-flint.

## classification

Run the scripts in this folder.

- `graphs.py` – the 37 reduced graphs other than C₃ and C₄, and the reduction of a graph.
- `direct.py <top>` – search for all connected granular graphs with at most `top` vertices that does not use the theorem, and
  comparison with the theorem. Ranks are computed modulo a prime.
- `complete.py` – a second proof that the list is complete, by induction on the number of vertices. It finds 55 critical graphs and
  writes them to `critical.pkl`.
- `homology_exact.py list`, `homology_exact.py critical` – integral homology (Smith normal forms) for the 37 graphs and for the 55
  critical graphs.
- `homology_full.cpp`, `cross.py` – a second program, for all weights, modulo 5 and 2³¹ − 1.
- `statement.py` – the items of Theorem 16 describe the same graphs as the reduction, for all graphs with at most 12 vertices.
- `charp.py` – characteristics 2 and 3 (Remark 18).
- `lean_lists.py` – the lists in the Lean files are the ones in `graphs.py` and in the figure in the paper.

## lean_gen

```
g++ -O2 -o traps traps.cpp
python search.py                    # the search among reduced graphs, writes states.pkl
python gen_search.py <outdir>       # SearchData.lean
python gen_basis.py <outdir> 8      # certificates for the 39 graphs, Basis1.lean, ..., Basis8.lean
python improve.py 100               # optional: cheaper certificates, by random choices; then gen_basis.py <outdir> 8 --keep
python gen_table.py <outdir>        # Basis.lean
python gen_bad.py                   # weights that show that the forbidden graphs are not granular
python gen_bad2.py find             # the weights that are still missing; repeat until there are 86
python gen_bad2.py write <outdir>   # Forbidden.lean, Forbidden1.lean, ..., Forbidden3.lean
python gen_list.py <outdir>         # ListData.lean, the items 2 to 11 of Theorem 16 and isomorphisms with the 39 graphs
```

The certificates in the repository were improved with random choices, so a new run gives other files of the same kind.
