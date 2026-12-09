# Recognizing Completely Reachable Automata in Linear Time

Lean 4 proofs accompanying the paper of the same title.

The development proves termination and correctness of the recognition scheme
and its sparse operational implementation. It characterizes all nonempty
unreachable sets of maximum cardinality, proves linear time and working-space
bounds in the specified word-RAM model, and proves the matching deterministic
adaptive transition-query lower bound.

The combined resource theorem covers complete deterministic automata with
`n >= 2` states and `sigma >= 2` letters, as does the paper's main theorem.
The output represents the maximum unreachable sets by their complements;
these complements are pairwise disjoint and have total size at most `n`.

## Build and check

Install [Lean through elan](https://lean-lang.org/documentation/setup/) and
Git. From the repository root, run:

```sh
lake exe cache get
sh scripts/check.sh
```

The first command downloads compiled Mathlib dependencies. The check script
builds every imported project module and audits the axiom dependencies of all
project declarations. An unexpected axiom, including `sorryAx`, fails the
check. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`
are permitted.

The versions are pinned:

- Lean **4.34.1** in `lean-toolchain`.
- Mathlib **v4.34.1** and all transitive dependencies in `lake-manifest.json`.

To run the two verification steps separately:

```sh
lake build
lake env lean scripts/CheckAxioms.lean
```

The GitHub Actions workflow performs the same build and axiom audit on pushes
and pull requests. Local verification results are recorded in
[docs/VERIFICATION.md](docs/VERIFICATION.md).

## Main results

All names below are in the `CompleteReachability` namespace.

| Result | Lean declaration |
| --- | --- |
| Combined correctness, termination, time, and working-space bounds | `Verification.full_verification_with_scc` |
| Correct decision and exact family of maximum unreachable sets | `Main.CorrectOutput` |
| Existence of a terminating recognition run | `Main.recognition_exists` |
| Total size of the output complements is at most `n` | `Main.CorrectOutput.total_size` |
| Universal deterministic transition-query lower bound | `Main.transition_query_lower_bound` |
| Mandatory allocation lower bound for this implementation | `Main.passing_space_lower_bound` |

For example, import the library and inspect the main endpoint with:

```lean
import CompleteReachability

#check CompleteReachability.Verification.full_verification_with_scc
#check CompleteReachability.Main.transition_query_lower_bound
```

## What the formalization checks

The SCC routine is supplied through explicit correctness and linear-resource
interfaces. The development checks the surrounding algorithm, the sizes and
results of its SCC calls, and the resulting resource bounds. It does not
reverify a particular implementation of Tarjan's algorithm.

The implementation is described by operational array/list transition systems
and resource counters. Mathematical finite sets, quotient types, and choices
also occur as proof data. The proved runtime concerns the stated RAM model;
the repository is a formal proof development, not an extracted executable
recognizer.

The Lean proofs retain an auxiliary reference graph for the component
argument. The current manuscript gives a direct proof through the orbit
quotient. Both proofs concern the same algorithm. See
[docs/FORMALIZATION.md](docs/FORMALIZATION.md) for the precise scope,
assumptions, and correspondence with the paper.

## Repository contents

| Path | Contents |
| --- | --- |
| `CompleteReachability.lean` | Library entry point |
| `CompleteReachability/` | Mathematical proofs, operational models, and resource bounds |
| `scripts/CheckAxioms.lean` | Audit of all project declarations |
| `scripts/check.sh` | Build and audit command |
| `docs/FORMALIZATION.md` | Paper-to-Lean correspondence and proof boundary |
| `docs/VERIFICATION.md` | Verification of this distribution |
| `paper/` | Matching manuscript source and compiled PDF |
| `.github/workflows/lean.yml` | Continuous integration |

The existing `CompleteReachability` namespace and public theorem names are
preserved. In particular, `DraftV30` and `V30Run` remain module names for
compatibility; they are not separate versions that need to be built.

## Attribution

The formalization was developed with assistance from OpenAI's language models
and is checked by the pinned Lean toolchain. Its mathematical scope and explicit
primitive interfaces are described above.
