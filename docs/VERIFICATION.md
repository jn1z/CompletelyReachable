# Verification of this distribution

Verified on **8 December 2026**, on Linux x86-64.

## Reproducible build

The source archive was extracted into a fresh directory without project
build products. Only the pinned external dependency cache was reused.
The following command completed successfully:

```sh
sh scripts/check.sh
```

It ran `lake build` followed by `lake env lean scripts/CheckAxioms.lean`.

| Check | Result |
| --- | --- |
| Production Lean modules | 79, all reachable from the root import |
| Library build | Passed, with zero compiler warnings and errors |
| Project declarations audited | 3,201 |
| Theorem declarations included in the audit | 1,953 |
| Unexpected axiom dependencies | None |

The checker permits only `propext`, `Classical.choice`, and `Quot.sound`.
Separate temporary probes confirmed that it rejects both an unused custom
axiom and a theorem containing `sorry`. Those intentionally invalid probes
are not included in the repository.

## Pinned dependencies

| Dependency | Version | Commit |
| --- | --- | --- |
| Lean | 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | v4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

`lake-manifest.json` records all nine Git dependency revisions. It contains
no local paths. Dependency checkouts, compiled Lean objects, and local build
caches are excluded from the source archive.

## Correspondence with the paper

The included manuscript has the title **Recognizing Completely Reachable
Automata in Linear Time**, in both the printed document and its PDF metadata.
It was compiled twice and the resulting twelve pages were rendered and checked.

The three pseudocode blocks retain all 103 instruction lines from the
manuscript used by the formalization. The paper-to-Lean correspondence and the
alternative organization of the component proof are documented in
[FORMALIZATION.md](FORMALIZATION.md).

This packaging revision changes module documentation but preserves every
existing production definition, theorem statement, and proof body. It replaces
historical review reports and obsolete manuscript copies with current
documentation, one matching manuscript, a dependency lock file, a build
script, and a GitHub Actions workflow.

The SCC interfaces are explicit hypotheses of the resource theorem. The axiom
audit does not remove those hypotheses or turn the formal operational model
into an extracted executable. Their precise scope is recorded in
[FORMALIZATION.md](FORMALIZATION.md).
