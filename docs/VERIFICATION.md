# Verification of this distribution

Verified on **10 December 2026**, on Linux x86-64, with Lean 4.36.0.

## Result

The main endpoint is
`CompleteReachability.Verification.full_verification_no_scc_assumptions`.
Its only input hypotheses are finite state and alphabet types with decidable
equality, the input automaton, and the paper's size conditions `n >= 2` and
`sigma >= 2`. It has no SCC implementation, correctness, time, or space
hypotheses.

The conclusion supplies an actual `ConcreteExecution`, the exact
`Main.CorrectOutput`, and the conservative RAM bounds

```text
time  <= 2048 * 1025 * sigma * n
words <=  512 * 1025 * sigma * n.
```

## Reproducible checks

From the repository root:

```sh
lake exe cache get
sh scripts/check.sh
```

The script runs these checks in order:

```sh
lake build
lake env lean scripts/CheckSCCExamples.lean
lake env lean scripts/CheckAxioms.lean
```

The full check script completed successfully after the toolchain upgrade and
SCC integration. It then passed again in a fresh copy of the source tree with
no project or vendored SCC build products. Only the pinned external dependency
cache was reused. All 94 project modules and 13 vendored modules were rebuilt;
the clean root build reported 2,845 jobs.

| Check | Result |
| --- | --- |
| Production project modules | 94, all reachable from the root import |
| Vendored SCC modules | 13 |
| Full library build | Passed |
| Computed SCC and wrapper examples | Passed |
| Project declarations audited | 4,018 |
| Project theorem declarations | 2,365 |
| Vendored Lasso declarations audited | 1,281 |
| Vendored theorem declarations | 861 |
| Unexpected axiom dependencies | None |

The compiler reports nonfatal module-import migration warnings from the older
import style and two deprecated-import warnings in existing proof files under
Lean 4.36. These do not indicate failed proofs. The source was not broadly
reformatted to suppress upgrade warnings.

The executable guards cover an empty vertex universe, isolated vertices,
repeated self-loops, duplicate edges, several components, a nonsink component
pointing into a sink component, owner indices, sink flags, and returned lists.
They run the concrete indexed, direct-list implementation.

The axiom audit includes public, private, and generated declarations in the
project and vendored Lasso namespaces. It permits only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; it rejects `sorryAx` and other
unexpected axioms, even in otherwise unused declarations. Separate signature
and dependency checks of the final theorem and
`Verification.ActualCalls.interfaces_correct` report exactly these same three
standard foundations.

## Pinned dependencies and source base

| Dependency | Version | Commit |
| --- | --- | --- |
| Lean | 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | v4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Lasso SCC source | Vendored Apache-2.0 subset | `221eed6f68db435a6336282cb78134ffa5bc0e6b` |
| Original CompleteReachability checkout | Patch base | `3ed10cac8c4d17db52c903a342b373443edcfa0f` |

`lake-manifest.json` pins the nine Git dependencies and the relative local
package `vendor/lasso`. The vendored package uses the same pinned Aesop and
Batteries revisions as Mathlib. Its license, source notices, and description
of local modifications are retained. Dependency checkouts, compiled objects,
and build caches are excluded from the source archive.

## What changed

The SCC proof is adapted from Lasso's proved Tarjan enumeration. Its invariant
is strengthened to establish a full partition. The local implementation
returns the popped vertex lists directly, prepares indexed adjacency once,
and uses a direct last-entry lowlink test. The resource development recovers
actual DFS branch traces, instruments the literal flush loop, simulates the
exact status-table mutations on fixed indexed arrays, and proves that generic
mark-processing loops are empty in this specialization.

The integration records actual input edge lists for the preliminary call,
every maintenance call, and the final call. The preliminary guard uses the
returned owner table; terminal output uses the returned sink lists. The
resource theorem sums the measured inventories of these calls. The earlier
parameterized theorems remain available, but are no longer the main endpoint.

Existing mathematical proofs and the manuscript are preserved. The one
required compatibility adjustment in an existing proof changes the
strong-induction case name from `h` to `ind` in `SchedulerImplementation`.

## Formal boundary

The verified time and space measures are the documented indexed word-RAM
inventories. The table simulation removes a hashing-complexity assumption from
that model. This is not a complexity theorem about evaluating Lean's
persistent values, function updates, or hash-table library, and it is not an
extracted production recognizer or a machine-code verification.

See [FORMALIZATION.md](FORMALIZATION.md) for the detailed module map,
mathematical scope, and correspondence with the paper.
