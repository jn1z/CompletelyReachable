# Formalization scope and correspondence with the paper

This development accompanies **Recognizing Completely Reachable Automata in
Linear Time**. The section and theorem numbers below refer to the manuscript
with an Algorithm Outline in Section 4, the mathematical scheme in Section 5,
implementation in Section 6, correctness in Section 7, complexity in Section 8,
and optimality in Section 9.

Lean declarations in this document are relative to the `CompleteReachability`
namespace. The root import is `import CompleteReachability`.

## Main statements

`Automaton Q Alphabet` specifies a total transition function. The states and
letters in the implementation results are finite types with decidable equality.
Write `n = Fintype.card Q` and `sigma = Fintype.card Alphabet`.

`Reachable A S` means that a word maps the entire state set onto `S`.
`CompletelyReachable A` quantifies over all nonempty state subsets.
`MaxUnreachable A W` means that `W` is nonempty, unreachable, and has maximum
cardinality among nonempty unreachable sets. It does not mean merely maximal
under inclusion.

| Statement | Main declaration |
| --- | --- |
| Termination, correct output, and linear time and working-space bounds without SCC assumptions | `Verification.full_verification_no_scc_assumptions` |
| Concrete SCC execution and per-call linear resources | `SCCResources.exists_execution`, `SCCResources.Execution.bounds` |
| Correctness of every completed recognition execution | `Main.Recognition.correct` |
| Exact interpretation of the Boolean decision and rejection output | `Main.CorrectOutput` |
| Pairwise disjointness and total size of returned complements | `Main.CorrectOutput.disjoint`, `Main.CorrectOutput.total_size` |
| Matching deterministic adaptive transition-query lower bound | `Main.transition_query_lower_bound` |
| Mandatory working-space lower bound for this implementation | `Main.passing_space_lower_bound` |

The combined theorem assumes `n >= 2` and `sigma >= 2`, exactly as Theorem 1.1
of the paper. It proves the existence of an operational execution with an
output `result` satisfying
`Main.CorrectOutput A result`, and resource values bounded by

```text
time  <= 2048 * 1025 * sigma * n
words <=  512 * 1025 * sigma * n.
```

The caller supplies neither a terminating run, graph invariants, amortized
bounds, nor an SCC correctness or resource contract. These are proved in the
development. A complete SCC call is bounded by `1024 * (vertices + occurrences)`
in both time and words. The displayed constants are conservative budgets for
the formal resource model, not measured running times or constants asserted
by the paper. The earlier `Verification.full_verification_with_scc` theorem
is retained as the parameterized interface for alternative backends.

### Rejection certificates

The output stores a family of small sets `C`. Their complements are precisely
the witnesses:

```text
MaxUnreachable A W
  iff there exists C in result.complements with W = Cᶜ.
```

The returned sets `C` are nonempty, proper, and pairwise disjoint, with
`sum C.card <= n`. These size and disjointness conclusions concern the stored
complements, not the generally larger unreachable sets `W`.

### Small state sets and alphabets

The combined resource theorem and matching worst-case lower bounds concern
`n, sigma >= 2`. The preliminaries' discussion of unary automata does not
extend the statement of Theorem 1.1.

The core result `RecognitionImplementation.complete_verification` assumes a
finite nonempty state type and a finite alphabet, with no lower bound on the
alphabet size. It supplies a terminating core run, its decision criterion,
exact witness family, and update/scheduler accounting. It therefore also
applies to one-state automata and to unary or empty alphabets.
`Main.Recognition.correct`, which includes the preliminary rejection branch,
requires `n >= 2` but imposes no lower bound on the alphabet size. The exported
existence statement `Main.recognition_exists` retains `sigma >= 2` in its
signature. The combined screening and resource endpoint is not asserted for
one-state or empty-alphabet inputs.

## Verified SCC backend and resource model

The concrete Tarjan routine is proved to satisfy the recognizer's explicit
interfaces. Its results provide:

- component indices that agree exactly for mutually reachable vertices;
- correct sink flags;
- complete, nonempty, duplicate-free, pairwise disjoint lists of sink SCCs.

The relevant interfaces include
`ComponentMaintenance.KStorage.ComponentsContract` and
`ComponentOutput.SinkLists`. `SCCIntegration.Partition` first records a complete
partition into exact mutual-reachability classes. Three counted passes assign
component owners, mark components with outgoing edges, and retain the sink
lists. These passes give `SCCResources.Execution.componentsContract` and
`SCCResources.Execution.sinkLists` for the actual computed result.

The SCC proof is based on the Apache-2.0 licensed Lasso Tarjan implementation,
vendored at commit `221eed6f68db435a6336282cb78134ffa5bc0e6b`. The local changes
strengthen Lasso's enumeration invariant with nonemptiness, maximality, and
pairwise disjointness. `SCCLasso.partition` translates that invariant to the
recognizer's graph/path definitions. `SCCLists` proves that storing each popped
live-stack slice directly yields the same component sets as Lasso's proved
enumeration. The actual routine retains neither search-state snapshots nor a
separate dense vertex table for each returned SCC. Its closing test reads the
top lowlink directly, rather than projecting the entire lowlink stack.

`SCCBackend` represents an arbitrary finite vertex type by `Fin n`, preserves
every input edge occurrence, constructs indexed adjacency headers once, and
maps the returned lists back through the same finite equivalence. Empty vertex
types are handled explicitly. Loops and duplicate occurrences are permitted;
`SCCAdjacency.build_entries` and `SCCBackend.succs_entries` identify the adjacency
entry count with the input occurrence count.

`SCCTraversal` and `SCCTraversalRun` connect the actual DFS branches to counters
for root tests, edge dispatches, pushes, cached adjacency entries, and popped
live entries. A decreasing potential gives linear bounds for every execution
prefix. `SCCFlush` proves that the counted flush loop is exactly the original
operation after its counter is erased. Its iteration count equals the number
of entries retired and copied to the result. `SCCResources.trace_outputEntries`
then identifies output length with those retirement counts. The per-call
resource theorem includes adjacency preparation, index conversions, search,
and the owner/sink wrapper.

The hash maps and sets in the imported proof denote the two global search
tables. `SCCMemory` represents them by fixed arrays of optional live indices
and dead flags; `SCCStorageTrace` recovers the table mutations from the actual
search trace and proves that the arrays execute those same mutations. These
are addressed RAM operations, with no worst-case hashing assumption. Finite
equivalences specify the vertex representation at the call boundary. They do
not require a runtime search over the vertex type.

The generic interface `ImplementationCost.SCCPrimitiveContract c cost` requires
`cost vertices occurrences <= c * (vertices + occurrences)`.
`SpaceUpper.SCCSpaceContract c space` imposes the corresponding working-word
bound. The space contract includes the routine's returned component data as
well as its temporary workspace. Those interfaces remain available, but are
not premises of the new combined theorem. `SCCCalls.Run` records the concrete
stored input graph at each quotient-graph call. `Verification.ActualCalls`
adds the preliminary permutation graph and the final graph, supplies a
verified invocation for each, and connects the component owners, sink flags,
and final list output to the original recognition proof. Both resource sums
use that same concrete call history. Repeated stored edge occurrences are
counted.

Other operations use the specified word-RAM accounting for indexed arrays,
linked-list entries, transition slots, parent traversals, and compression
writes. Arrays have indexed function-update semantics in Lean. Finite sets,
quotient types, and classical choices also occur as mathematical proof data.
The proved bounds concern the specified operational implementation; they are
not claims about the cost of evaluating these mathematical definitions in Lean.
This repository is a formal proof development, not an extracted production
recognizer or a verification of generated machine code.

The time lower bound applies to every correct deterministic adaptive
transition-query program in the stated model. The space lower bound counts
the mandatory arrays of the analyzed implementation. It is not a lower bound
on the auxiliary space of every possible recognition algorithm.

## Relation to the manuscript's component proof

The three algorithm blocks agree with the current manuscript. The Lean proof
of component maintenance retains an auxiliary graph `H` and the history of
selected implications. In the formalization, `ComponentMaintenance.reference`
constructs this graph from `Data.selected`; the stored state graph is
`ComponentMaintenance.graph`, obtained from `Data.edges`. The reference graph
and history are proof data, not additional runtime graphs in the resource
model.

The manuscript now proves the component structure directly using `G`, its
invariant partition, and the orbit quotient. Lean establishes the required
component, sink, and action properties through the auxiliary reference graph.
Thus the implementation is verified by an alternative organization of the
proof; the development is not a line-by-line translation of every current
manuscript argument. In particular, the current abstract formulation of
Lemma 5.4 is represented by the reference-graph results used to verify the
same algorithm.

The established module and namespace names `DraftV30` and `V30Run` are retained
to preserve their import paths and theorem names. They do not select a
different implementation.

## Paper-to-Lean map

All module names below are under `CompleteReachability/`.

| Paper result | Main modules and declarations |
| --- | --- |
| Theorem 1.1: combined result | `VerificationComplete`: `Verification.full_verification_no_scc_assumptions`; `Main`: `transition_query_lower_bound`, `passing_space_lower_bound` |
| Lemma 3.1: witness preimages | `Core`: `MaxUnreachable.preimage`, `card_preimage`, `unique_preimage`, `disjoint_duplicate` |
| Corollary 3.2: disjoint witness complements | `Core`: `MaxUnreachable.union_eq_univ`; `Main`: `CorrectOutput.disjoint` |
| Lemma 3.3: preimage-closed families | `Core`: `minimum_compl_unreachable_of_preimage_closed`, `compl_unreachable_of_preimage_closed` |
| Lemma 3.4: sink components | `Graph`: `exists_sink_subset`, `minimumSink_card_le_closed`, `minimumSink_of_closed_card_eq`; `GraphBounds` |
| Section 3.1: safe edges | `Reduction`: `EdgeSound`, `GraphSound.closed_compl`; `Graph`: `closed_path`; `PermutationAction`: `safe_action_image` |
| Lemma 5.1: preliminary orbit test | `DraftV30`: `orbit_criterion`, `orbit_failure_certificates`; `PreprocessingOrbit`: `screen_pass_iff` |
| Lemma 5.2: candidate safety | `DraftV30`: `Candidate`, `Eligible`, `eligible_implication_safe` |
| Theorem 5.3: terminal criterion | `DraftV30`: `terminal_correct`; `Main`: `terminal_output_correct` |
| Lemma 5.4: component and orbit structure | `OrbitStructure`, `ActionStructure`, `ComponentUpdateCorrect`; see the alternative proof organization above |
| Algorithm 1: component maintenance | `ComponentUpdate`, `ComponentOutgoing`, `ComponentOutgoingAction`, `ComponentAccess`, `ComponentMarkReset`, `Representative`, `ComponentCosted` |
| Algorithm 2: recognition | `SchedulerImplementation` and its supporting modules; `RecognitionImplementation` and `RecognitionImplementationCorrect` |
| Algorithm 3: permutation closure | `ClosureImplementation` and its supporting modules; `PermutationFold` |
| Lemma 7.1: closure correctness | `ClosureImplementationComplete`: `CloseRun.correct`; `ClosureImplementationSearchedRun`: `SearchedRun.correct`, `searched_close_exists` |
| Lemma 7.2: maintenance correctness | `ComponentUpdateCorrect`: `ComponentMaintenance.Update.preserves`, `Update.current_path` |
| Theorem 7.3: implementation correctness | `RecognitionImplementationCorrect`: `Run.correct_at_halt`, `terminal_run_exists` |
| SCC subroutine used by the implementation | `SCCLasso`, `SCCLists`, `SCCBackend`, `SCCIntegration`; vendored `Lasso.SCC.TarjanSCC` |
| SCC time and working space | `SCCTraversal`, `SCCTraversalRun`, `SCCFlush`, `SCCMemory`, `SCCStorageTrace`, `SCCResources`, `SCCExecution` |
| Lemma 8.1: maintenance cost | `MaintenanceRun`, `QueryAccounting`, `ComponentCosted`, `ImplementationCost`, `SCCAccounting`, `SCCCalls` |
| Theorem 8.2: time, working space, output | `VerificationComplete`, `VerificationSCC`, `SpaceUpper`, `SpaceAllocation`, `ComponentOutputMain`, `Storage` |
| Theorem 9.1: transition-query lower bound | `LowerBound`; `DecisionTree.worst_case_lower_bound`; `Main.transition_query_lower_bound` |

The project pins Lean 4.36.0 and Mathlib v4.36.0. The build checks the imported
production modules, and the axiom audit checks every project and vendored
Lasso declaration, including private and generated declarations. The permitted
logical foundations are `propext`, `Classical.choice`, and `Quot.sound`; no
application-specific axiom or proof placeholder is part of the development.
The new combined endpoint has no SCC-contract hypotheses. Source attribution,
the retained Apache license, and the list of local changes are in
`vendor/lasso/UPSTREAM.md`.
