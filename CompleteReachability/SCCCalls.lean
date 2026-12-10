import CompleteReachability.SCCAccounting
import CompleteReachability.ComponentKStorage
import CompleteReachability.PreprocessingOrbit
import CompleteReachability.ComponentOutputMain

/-!
# The actual graphs passed to the SCC implementation

`SCCAccounting` records the vertex and edge-occurrence counts used by the
global estimate.  This module additionally records the stored edge lists of
the calls on `K`.  Each list is taken immediately after the guarded insertion
in the same component-maintenance execution.  Its mathematical graph is the
updated `K`; it is not a graph reconstructed from just a size bound.
-/

namespace CompleteReachability.SCCCalls

open RecognitionImplementation ComponentMaintenance

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

local instance (A : Automaton Q Alphabet) : Fintype (PermutationAction.Label A) :=
  Subtype.fintype (fun a => excluded A a = ∅)

abbrev Edge (A : Automaton Q Alphabet) :=
  PermutationAction.OrbitIndex A × PermutationAction.OrbitIndex A

def sizes (A : Automaton Q Alphabet) (graphs : List (List (Edge A))) :
    List SCCAccounting.Call :=
  graphs.map (fun edges => (Fintype.card (PermutationAction.OrbitIndex A), edges.length))

def nextCalls (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (edges : List (Edge A)) : List (List (Edge A)) := by
  classical
  exact if Internal d.K (PermutationAction.orbit A) s t then []
    else [KStorage.appendEdge (PermutationAction.orbit A) d s t edges]

inductive Run (A : Automaton Q Alphabet) :
    Data A → (Q → Q) → MaintenanceRun.Totals →
      List (Edge A) → List (List (Edge A)) → Prop
  | initial : Run A (initialData A) id MaintenanceRun.zero [] []
  | step {d d' : Data A} {p p' : Q → Q} {total : MaintenanceRun.Totals}
      {edges : List (Edge A)} {graphs : List (List (Edge A))} {s t : Q}
      {pairs : List (Q × Q)} {visits pops : Nat} {work : ComponentCosted.Work}
      (previous : Run A d p total edges graphs)
      (source : Sink (ComponentMaintenance.graph d) (component (ComponentMaintenance.graph d) s))
      (external : t ∉ component (ComponentMaintenance.graph d) s)
      (execution : MaintenanceRun.CountedUpdate d p s t d' p' pairs visits pops work) :
      Run A d' p' (MaintenanceRun.advance A d s t work visits pops total)
        (KStorage.appendEdge (PermutationAction.orbit A) d s t edges)
        (graphs ++ nextCalls A d s t edges)

theorem Run.storage {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {edges : List (Edge A)} {graphs : List (List (Edge A))}
    (h : Run A d p total edges graphs) :
    KStorage.Run (PermutationAction.letterPerm A) (PermutationAction.orbit A)
      d edges total.Kinsertions := by
  induction h with
  | initial => exact .initial
  | step _ _ _ execution ih => exact .update ih execution.forget

theorem Run.represents {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {edges : List (Edge A)} {graphs : List (List (Edge A))}
    (h : Run A d p total edges graphs) : d.K = KStorage.storedGraph edges :=
  h.storage.represents

theorem Run.edge_count {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {edges : List (Edge A)} {graphs : List (List (Edge A))}
    (h : Run A d p total edges graphs) : edges.length = total.Kinsertions :=
  h.storage.length_eq

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem nextCalls_sizes (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (edges : List (Edge A)) (total : MaintenanceRun.Totals)
    (he : edges.length = total.Kinsertions) :
    sizes A (nextCalls A d s t edges) = SCCAccounting.stepCalls A d s t total := by
  classical
  by_cases hi : Internal d.K (PermutationAction.orbit A) s t
  · simp [nextCalls, sizes, SCCAccounting.stepCalls, Kinsertions, hi]
  · simp [nextCalls, sizes, SCCAccounting.stepCalls, Kinsertions,
      KStorage.appendEdge, hi, he, ImplementationCost.orbitCount]

theorem Run.accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {edges : List (Edge A)} {graphs : List (List (Edge A))}
    (h : Run A d p total edges graphs) :
    SCCAccounting.Run A d p total (sizes A graphs) := by
  induction h with
  | initial => exact .initial
  | @step d d' p p' total edges graphs s t pairs visits pops work previous source external execution ih =>
      have hs := SCCAccounting.Run.step ih source external execution
      simpa only [sizes, List.map_append, ← nextCalls_sizes A d s t edges total previous.edge_count]
        using hs

theorem realize {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d p total) :
    ∃ edges graphs, Run A d p total edges graphs := by
  induction h with
  | initial => exact ⟨[], [], .initial⟩
  | step _ source external execution ih =>
      obtain ⟨edges, graphs, previous⟩ := ih
      exact ⟨_, _, .step previous source external execution⟩

/-- The concrete graph snapshots have exactly the same total input volume as
the previously established SCC call accounting. -/
theorem Run.full_volume {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {edges : List (Edge A)} {graphs : List (List (Edge A))}
    (h : Run A d p total edges graphs) :
    SCCAccounting.volume (SCCAccounting.fullCalls A d (sizes A graphs)) =
      ImplementationCost.SCCUnits A d total := h.accounting.full_volume

omit [Fintype Alphabet] [DecidableEq Alphabet] in
/-- Comparing computed owners performs exactly the component test in the
maintenance guard, for any represented stored `K` graph. -/
theorem owner_internal_iff {A : Automaton Q Alphabet} {d : Data A}
    {edges : List (Edge A)} (hrep : d.K = KStorage.storedGraph edges)
    {c work : ℕ} {owner : PermutationAction.OrbitIndex A → PermutationAction.OrbitIndex A}
    {sink : PermutationAction.OrbitIndex A → Bool}
    (hc : KStorage.ComponentsContract c edges owner sink work) (s t : Q) :
    owner (PermutationAction.orbit A s) = owner (PermutationAction.orbit A t) ↔
      Internal d.K (PermutationAction.orbit A) s t := by
  unfold Internal
  rw [hrep]
  exact hc.component_eq (PermutationAction.orbit A s) (PermutationAction.orbit A t)

omit [Fintype Alphabet] [DecidableEq Alphabet] in
/-- The computed flags can replace every mathematical sink test in a
scheduler snapshot without changing its chosen candidate. -/
theorem sink_flags_eq {A : Automaton Q Alphabet} {d : Data A}
    {edges : List (Edge A)} (hrep : d.K = KStorage.storedGraph edges)
    {c work : ℕ} {owner : PermutationAction.OrbitIndex A → PermutationAction.OrbitIndex A}
    {sink : PermutationAction.OrbitIndex A → Bool}
    (hc : KStorage.ComponentsContract c edges owner sink work) (pick : Alphabet → Q) :
    (fun a => sink (PermutationAction.orbit A (pick a))) = flags pick d := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [hc.sink_eq]
  simp only [flags, decide_eq_true_eq, hrep]

omit [DecidableEq Alphabet] in
/-- The initial computed owner table represents exactly the permutation
orbits used throughout the recognition proof. -/
theorem initial_indices_correct (A : Automaton Q Alphabet)
    {c work : ℕ} {owner : Q → Q} {sink : Q → Bool}
    (hc : KStorage.ComponentsContract c (PreprocessingOrbit.permutationEdges A)
      owner sink work) (x y : Q) :
    owner x = owner y ↔ PermutationAction.orbit A x = PermutationAction.orbit A y :=
  PreprocessingOrbit.scc_indices_iff A owner hc.component_eq x y

omit [Fintype Alphabet] [DecidableEq Alphabet] in
/-- The concrete returned sink lists feed the already verified minimum-list
selection and acceptance test, yielding the exact mathematical output. -/
theorem final_output_eq [Nonempty Q] {A : Automaton Q Alphabet} (d : Data A)
    {lists : List (List Q)} (hs : ComponentOutput.SinkLists (KStorage.storedGraph d.edges) lists) :
    (ComponentOutput.terminal (Fintype.card Q) lists).view =
      Main.terminalOutput (ComponentMaintenance.graph d) :=
  (ComponentOutput.terminal_realizes hs).1

end
end CompleteReachability.SCCCalls
