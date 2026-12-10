import CompleteReachability.ClosureImplementationSearchCost
import CompleteReachability.ClosureImplementationCost
import CompleteReachability.ClosureImplementationParent

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]
variable [Fintype Q] [Fintype Label]

/-- Close with the connected-component primitive expanded to the paper's
actual Work/Equalities FIFO search.  Its Vertices discovery order is passed
unchanged to the incident-transition loop.  The edge list is the sequence
of emission events (a head-list implementation stores its reversal). -/
inductive SearchedRun : State Q Label → State Q Label → List (Q × Q) → Prop
  | done (s : State Q Label) (empty : s.machine.pending = []) : SearchedRun s s []
  | step {s t : State Q Label} {scanFinal : PendingSearch.State Q} {processed : List Q}
      (idempotent : ∀ q, s.root (s.root q) = s.root q)
      (pendingRoots : PendingRoots s.root s.machine.pending)
      (nonempty : s.machine.pending ≠ [])
      (search : PendingSearch.WorkRun (PendingSearch.neighbors s.machine.pending)
        PendingSearch.initial (s.machine.pending.map Prod.fst) scanFinal processed)
      {edges : List (Q × Q)}
      (tail : SearchedRun (batch s (PendingSearch.searchComponents idempotent pendingRoots search))
        t edges) :
      SearchedRun s t (PendingSearch.outputEdges scanFinal ++ edges)

/-- Refinement to the already verified closure machine.  The induction proves
a permutation of the full emitted list, yielding both edge membership and length. -/
theorem SearchedRun.abstract {s t : State Q Label} {edges : List (Q × Q)}
    (h : SearchedRun s t edges) :
    ∃ canonical, CloseRun s t canonical ∧
      (∀ pair, pair ∈ edges ↔ pair ∈ canonical) ∧ edges.length = canonical.length := by
  suffices ∃ canonical, CloseRun s t canonical ∧ edges.Perm canonical by
    obtain ⟨canonical, run, hp⟩ := this
    exact ⟨canonical, run, fun _ => hp.mem_iff, hp.length_eq⟩
  induction h with
  | done s he => exact ⟨[], .done s he, .nil⟩
  | @step s t scanFinal processed hi hp hn search edges tail ih =>
      obtain ⟨canonical, hrun, hperm⟩ := ih
      let c := PendingSearch.searchComponents hi hp search
      exact ⟨emitted c ++ canonical, .step c hn hrun,
        (PendingSearch.search_output_perm hi hp search).append hperm⟩

theorem SearchedRun.correct {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : SearchedRun s t edges) (hs : WellFormed P s) :
    classes t = PermutationFold.closure P
      (fun x y => classes s x y ∨ (x, y) ∈ s.machine.pending) := by
  obtain ⟨canonical, hrun, _, _⟩ := h.abstract
  exact hrun.correct hs

theorem SearchedRun.emitted_exact {s t : State Q Label} {edges : List (Q × Q)}
    (h : SearchedRun s t edges) (hi : ∀ q, s.root (s.root q) = s.root q) :
    pendingSetoid (classes s) edges = classes t := by
  obtain ⟨canonical, hrun, hmem, _⟩ := h.abstract
  rw [← hrun.emitted_exact hi]
  exact pendingSetoid_congr _ hmem

theorem SearchedRun.cost {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : SearchedRun s t edges) (hs : WellFormed P s) :
    ∃ canonical w, CountedRun s t canonical w ∧ edges.length = canonical.length ∧
      w.primitiveSteps (Fintype.card Label) edges.length ≤
        3 * s.machine.pending.length + 80 * (Fintype.card Label + 1) * w.retired := by
  obtain ⟨canonical, hrun, _, hlength⟩ := h.abstract
  obtain ⟨w, hw⟩ := hrun.counted
  refine ⟨canonical, w, hw, hlength, ?_⟩
  rw [hlength]
  exact hw.retired_cost hs

/-- The complete source-level Close routine terminates, including its own
Work/Equalities searches, and uses the resulting concrete vertex orders. -/
theorem searched_close_exists {P : Label → Equiv.Perm Q}
    (s : State Q Label) (hs : WellFormed P s) : ∃ t edges, SearchedRun s t edges := by
  by_cases he : s.machine.pending = []
  · exact ⟨s, [], .done s he⟩
  · obtain ⟨scanFinal, processed, hsearch⟩ := PendingSearch.work_exists
      (PendingSearch.neighbors s.machine.pending) PendingSearch.initial
      (s.machine.pending.map Prod.fst)
    let c := PendingSearch.searchComponents hs.idempotent hs.pendingRoots hsearch
    obtain ⟨t, edges, ht⟩ := searched_close_exists (batch s c) (batch_wellFormed hs c)
    exact ⟨t, PendingSearch.outputEdges scanFinal ++ edges,
      .step hs.idempotent hs.pendingRoots he hsearch ht⟩
termination_by (roots s.root).card
decreasing_by exact roots_decrease c hs.pendingRoots he

/-- Abstract termination is a consequence of the concrete FIFO execution;
there is no second, independent termination argument for the abstraction. -/
theorem close_exists {P : Label → Equiv.Perm Q} (s : State Q Label) (hs : WellFormed P s) :
    ∃ t edges, CloseRun s t edges := by
  obtain ⟨t, events, h⟩ := searched_close_exists s hs
  obtain ⟨edges, run, _, _⟩ := h.abstract
  exact ⟨t, edges, run⟩

end CompleteReachability.ClosureImplementation
