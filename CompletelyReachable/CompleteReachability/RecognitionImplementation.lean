import CompleteReachability.RecognitionImplementationSupport
import CompleteReachability.ComponentUpdateInvariant

/-!
# The concrete combined recognition algorithm

`Run` performs the initial pass, then repeats the actual last-candidate choice,
Algorithm 1's operational `Update`, and Algorithm 2's counted refresh. Its
constructors contain no graph-correctness, scheduler-invariant, or complexity
assumptions. Component maintenance's closure and outgoing traversals remain
visible in the update witnesses.
-/

namespace CompleteReachability
namespace RecognitionImplementation

open SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

abbrev Data (A : Automaton Q Alphabet) :=
  ComponentMaintenance.Data Q (PermutationAction.OrbitIndex A) (PermutationAction.Label A)

abbrev initialData (A : Automaton Q Alphabet) : Data A :=
  ComponentMaintenance.initialData (PermutationAction.letterPerm A)

def adjacency {A : Automaton Q Alphabet} (d : Data A) : Adjacency Q :=
  addedNeighbors d.edges

omit [Fintype Alphabet] [DecidableEq Alphabet] in
@[simp] theorem adjacency_graph {A : Automaton Q Alphabet} (d : Data A) :
    SchedulerImplementation.graph (adjacency d) = ComponentMaintenance.graph d :=
  graph_addedNeighbors d.edges

omit [Fintype Alphabet] [DecidableEq Alphabet] in
@[simp] theorem initial_adjacency (A : Automaton Q Alphabet) :
    adjacency (initialData A) = fun _ => [] := rfl

abbrev Reference {A : Automaton Q Alphabet} (d : Data A) : Graph Q :=
  ComponentMaintenance.reference (Γ := PermutationAction.ActionGroup A) d

abbrev Valid {A : Automaton Q Alphabet} (d : Data A) : Prop :=
  ComponentMaintenance.Invariant (Γ := PermutationAction.ActionGroup A)
    (PermutationAction.letterPerm A) (PermutationAction.orbit A) d

abbrev Update {A : Automaton Q Alphabet} (d : Data A) (s t : Q) (d' : Data A)
    (pairs : List (Q × Q)) (visits pops : ℕ) : Prop :=
  ComponentMaintenance.Update (PermutationAction.letterPerm A) (PermutationAction.orbit A)
    d s t d' pairs visits pops

/-- The stored sink flag of the chosen excluded state's orbit component. -/
def flags {A : Automaton Q Alphabet} (pick : Alphabet → Q) (d : Data A) : Alphabet → Bool := by
  classical
  exact fun a => decide (Sink d.K (component d.K (PermutationAction.orbit A (pick a))))

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem flags_correct {A : Automaton Q Alphabet} {pick : Alphabet → Q} {d : Data A}
    (h : Valid d) (a : Alphabet) :
    flags pick d a = true ↔
      Sink (SchedulerImplementation.graph (adjacency d))
        (component (SchedulerImplementation.graph (adjacency d)) (pick a)) := by
  classical
  rw [adjacency_graph]
  simp only [flags, decide_eq_true_eq]
  exact (h.state_sink_iff_orbit_sink (PermutationAction.orbit_transitive A)
    (PermutationAction.orbit_smul A) (pick a)).symm

theorem update_batch {A : Automaton Q Alphabet} {d d' : Data A} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ} (h : Update d s t d' pairs visits pops) :
    Batch (adjacency d) (adjacency d') pairs := by
  unfold adjacency
  rw [h.shape.1]
  exact Batch.of_edges_append _ _

/-- One index records completed component updates; its successor is exactly
the number of complete letter passes. The outgoing counters are retained for
the component-cost proof. -/
inductive Run (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) :
    Data A → (Alphabet → Row Q) → ℕ → (Alphabet → Ledger) → ℕ → ℕ → Prop
  | initial {raw : Alphabet → Row Q} {work : Alphabet → ℕ}
      (pass : Pass A pick (fun _ => []) []
        (fun a => initialRow (excluded A a) (dup a)) raw work) :
      Run A pick dup (initialData A) (fun a => pruneRow (raw a)) 0
        (fun a => nextLedger zeroLedger (initialRow (excluded A a) (dup a)) (raw a) (work a)) 0 0
  | update {d d' : Data A} {before raw : Alphabet → Row Q}
      {updates outgoingVisits outgoingPops visits pops : ℕ}
      {ledger : Alphabet → Ledger} {work : Alphabet → ℕ} {a : Alphabet} {t : Q}
      {pairs : List (Q × Q)}
      (previous : Run A pick dup d before updates ledger outgoingVisits outgoingPops)
      (chosen : choice A before (flags pick d) = some (a,t))
      (component : Update d (pick a) t d' pairs visits pops)
      (pass : Pass A pick (adjacency d') pairs before raw work) :
      Run A pick dup d' (fun a => pruneRow (raw a)) (updates+1)
        (fun a => nextLedger (ledger a) (before a) (raw a) (work a))
        (outgoingVisits+visits) (outgoingPops+pops)

theorem initial_run_exists (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) :
    ∃ rows ledger, Run A pick dup (initialData A) rows 0 ledger 0 0 := by
  obtain ⟨raw, work, hp⟩ := pass_exists A pick (fun _ => []) []
    (fun a => initialRow (excluded A a) (dup a))
  exact ⟨_, _, .initial hp⟩

theorem Run.scheduler_trace {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    SchedulerRun A pick dup (singulars A) (adjacency d) rows (updates+1) d.edges.length ledger := by
  induction h with
  | initial hp =>
      have hb : Batch (fun _ : Q => []) (fun _ => []) [] := by
        intro q
        exact List.Perm.refl []
      have hs := SchedulerRun.refresh (A := A) (pick := pick) (dup := dup)
        (letters := singulars A) SchedulerRun.initial hb hp
      exact hs
  | update _ _ hc hp ih =>
      have hs := SchedulerRun.refresh ih (update_batch hc) hp
      simpa only [hc.shape.1, List.length_append, Nat.add_comm] using hs

theorem Run.selected_count {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    d.selected.length = updates := by
  induction h with
  | initial => rfl
  | update _ _ hc _ ih => rw [hc.shape.2.1, List.length_cons, ih]

theorem Run.scheduler_bounds {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    (∑ a ∈ singulars A, (ledger a).work) ≤
      (singulars A).card * (2 * Fintype.card Q + 2 + updates + 7 * d.edges.length) ∧
    (∑ a ∈ singulars A, (rows a).ready.length) ≤ (singulars A).card * (1 + 2 * d.edges.length) ∧
    (∑ a ∈ singulars A, (1 + (ledger a).pushes)) ≤ (singulars A).card * (1 + 2 * d.edges.length) ∧
    (∑ a ∈ singulars A, (ledger a).pops) ≤ ∑ a ∈ singulars A, (1 + (ledger a).pushes) := by
  have heq : 2 * Fintype.card Q + 1 + (updates+1) + 7 * d.edges.length =
      2 * Fintype.card Q + 2 + updates + 7 * d.edges.length := by omega
  simpa only [heq] using h.scheduler_trace.bounds

end
end RecognitionImplementation
end CompleteReachability
