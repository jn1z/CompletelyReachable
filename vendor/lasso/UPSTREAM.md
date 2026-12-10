# Lasso SCC proof subset

Source: https://github.com/verse-lab/Lasso

Commit: `221eed6f68db435a6336282cb78134ffa5bc0e6b`.

These thirteen Lean modules are the transitive Lasso dependencies of
`Lasso.SCC.TarjanSCC`. They are distributed under the upstream Apache 2.0
license, retained in `LICENSE`. Upstream source notices remain in each file.

Local changes are marked in the modified modules. General proof tactics are
imported from Aesop and Batteries directly instead of through Lentil. The
enumeration invariant additionally records nonemptiness, maximality, and
pairwise disjointness of returned components. The project uses the
snapshot-free SCC enumeration justified by the upstream refinement theorem.

The consumer-side files `CompleteReachability/SCCLasso.lean` and
`CompleteReachability/SCCLists.lean` translate the strengthened result to the
recognizer. `SCCLists` adapts the upstream snapshot-erasure simulation to a
direct output of live-stack slices. Its specialized Tarjan closing test reads
the top frame directly, avoiding repeated construction of the proof view's
entire lowlink projection. The indexed-table, adjacency, traversal-count, and
resource modules are part of the local development.
