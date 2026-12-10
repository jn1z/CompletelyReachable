import CompleteReachability.RecognitionImplementationCorrect
import CompleteReachability.ComponentCosted

/-!
# Cumulative operation counts of the actual component-maintenance run

The only step premises are the selected sink/external guard and a literal
`CountedUpdate`. All graph, parent, occurrence, retirement, query, and work
budgets are derived below. Graph scans are charged by vertices plus stored
edge occurrences; their conversion to RAM time uses the SCC primitive's
linear-time contract.
-/

namespace CompleteReachability
namespace MaintenanceRun

open RecognitionImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype Alphabet] [DecidableEq Alphabet]

structure Totals where
  updates : ℕ
  Kinsertions : ℕ
  Kmergers : ℕ
  inputs : ℕ
  retired : ℕ
  closureWork : ℕ
  sweeps : ℕ
  queries : ℕ
  outgoingVisits : ℕ
  outgoingPops : ℕ
  Kscan : ℕ
  Gscan : ℕ

def zero : Totals := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

def advance (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (w : ComponentCosted.Work) (visits pops : ℕ) (old : Totals) : Totals :=
  let insertions := ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t
  let mergers := ComponentMaintenance.Kmergers (PermutationAction.orbit A) d s t
  ⟨old.updates+1, old.Kinsertions+insertions, old.Kmergers+mergers,
    old.inputs+w.inputPairs, old.retired+w.closure.retired,
    old.closureWork+w.closure.primitiveSteps (Fintype.card (PermutationAction.Label A))
      (2*w.closure.retired),
    old.sweeps+w.sweepCalls, old.queries+w.queryCalls,
    old.outgoingVisits+visits, old.outgoingPops+pops,
    old.Kscan+insertions*(Fintype.card (PermutationAction.OrbitIndex A)+old.Kinsertions+insertions),
    old.Gscan+mergers*(Fintype.card Q+d.edges.length)⟩

abbrev CountedUpdate {A : Automaton Q Alphabet} (d : Data A) (p : Q → Q)
    (s t : Q) (d' : Data A) (p' : Q → Q) (pairs : List (Q × Q))
    (visits pops : ℕ) (w : ComponentCosted.Work) : Prop :=
  ComponentCosted.CountedUpdate (PermutationAction.letterPerm A) (PermutationAction.orbit A)
    d p s t d' p' pairs visits pops w

inductive Run (A : Automaton Q Alphabet) : Data A → (Q → Q) → Totals → Prop
  | initial : Run A (initialData A) id zero
  | step {d d' : Data A} {p p' : Q → Q} {total : Totals} {s t : Q}
      {pairs : List (Q × Q)} {visits pops : ℕ} {w : ComponentCosted.Work}
      (previous : Run A d p total)
      (source : Sink (ComponentMaintenance.graph d) (component (ComponentMaintenance.graph d) s))
      (external : t ∉ component (ComponentMaintenance.graph d) s)
      (execution : CountedUpdate d p s t d' p' pairs visits pops w) :
      Run A d' p' (advance A d s t w visits pops total)

omit [Nonempty Q] in
theorem Run.invariants {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    Valid d ∧ Representative.Forest p ∧ Representative.RootMap p d.fold.root := by
  induction h with
  | initial =>
      refine ⟨ComponentMaintenance.initial_invariant _ _, ?_, ?_⟩
      · exact ⟨fun _ => 0, fun _ hn => False.elim (hn rfl)⟩
      · exact fun _ => ⟨rfl,rfl,fun _ => rfl⟩
  | step previous source external execution ih =>
      have hnext := ComponentMaintenance.Update.preserves
        (PermutationAction.generator A) (PermutationAction.generators_generate A)
        (fun _ _ => rfl) execution.forget ih.1 (PermutationAction.orbit_transitive A)
        (PermutationAction.orbit_smul A) source
      exact ⟨hnext,execution.parents ih.1.fold_wellFormed ih.2.1 ih.2.2⟩

omit [Nonempty Q] in
theorem Run.graph_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    d.edges.length + 2*(components (ComponentMaintenance.graph d)).card +
      (sinks (ComponentMaintenance.graph d)).card ≤ 3*Fintype.card Q ∧
    total.outgoingVisits + (sinks (ComponentMaintenance.graph d)).card ≤ Fintype.card Q ∧
    total.outgoingPops ≤ total.updates +
      Fintype.card (PermutationAction.Label A)*total.outgoingVisits ∧
    total.updates + graphPotential (ComponentMaintenance.graph d) ≤ 2*Fintype.card Q := by
  induction h with
  | initial =>
      have hc := SparseAccounting.components_card_le (ComponentMaintenance.graph (initialData A))
      have hs := sinks_card_le (ComponentMaintenance.graph (initialData A))
      have hp := graphPotential_le (ComponentMaintenance.graph (initialData A))
      change 0 + 2*(components (ComponentMaintenance.graph (initialData A))).card +
          (sinks (ComponentMaintenance.graph (initialData A))).card ≤ _ ∧
        0 + (sinks (ComponentMaintenance.graph (initialData A))).card ≤ _ ∧
        0 ≤ 0 + Fintype.card (PermutationAction.Label A)*0 ∧
        0 + graphPotential (ComponentMaintenance.graph (initialData A)) ≤ _
      omega
  | step previous source external execution ih =>
      have old := previous.invariants
      have next := (Run.step previous source external execution).invariants
      have counts := ComponentMaintenance.Update.paid
        (PermutationAction.generator A) (fun _ _ => rfl) execution.forget old.1 next.1
        (PermutationAction.orbit_smul A) source
      have hp := graphPotential_strict_path execution.forget.extends source external
        (execution.forget.current_path next.1)
      have he := congrArg List.length execution.forget.shape.1
      simp only [List.length_append] at he
      simp only [advance]
      rcases ih with ⟨ih₁,ih₂,ih₃,ih₄⟩
      rcases counts with ⟨ce,cv,cp⟩
      simp only [Nat.mul_add]
      omega

omit [Nonempty Q] in
theorem Run.retirement_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.retired + (ClosureImplementation.roots d.fold.root).card = Fintype.card Q := by
  induction h with
  | initial =>
      simp [zero,initialData,ComponentMaintenance.initialData,
        ClosureImplementation.initial,ClosureImplementation.roots]
  | step previous source external execution ih =>
      have hr := execution.retirement
      simp only [advance]
      omega

omit [Nonempty Q] in
theorem Run.input_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.inputs + OccurrenceAccounting.unresolvedCount d.fold.root d.edges ≤
      d.edges.length + total.updates := by
  induction h with
  | initial => simp [zero,initialData,ComponentMaintenance.initialData,
      OccurrenceAccounting.unresolvedCount]
  | step previous source external execution ih =>
      have old := previous.invariants
      have next := (Run.step previous source external execution).invariants
      have hi := execution.forget.inputs_paid old.1 next.1
        (PermutationAction.orbit_transitive A) (PermutationAction.orbit_smul A)
      rw [← execution.input_eq] at hi
      have he := congrArg List.length execution.forget.shape.1
      simp only [List.length_append] at he
      simp only [advance]
      omega

omit [Nonempty Q] in
theorem Run.quotient_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.Kinsertions + graphPotential d.K ≤ 2*Fintype.card (PermutationAction.OrbitIndex A) ∧
    total.Kmergers + (components d.K).card ≤ Fintype.card (PermutationAction.OrbitIndex A) := by
  induction h with
  | initial =>
      have hp := graphPotential_le (initialData A).K
      have hc := SparseAccounting.components_card_le (initialData A).K
      simpa only [zero,zero_add] using And.intro hp hc
  | step previous source external execution ih =>
      have hk := execution.forget.Kinsertions_paid previous.invariants.1
        (PermutationAction.orbit_transitive A) (PermutationAction.orbit_smul A) source
      have hm := execution.forget.Kmergers_paid
      simp only [advance]
      omega

omit [Nonempty Q] in
theorem Run.query_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.queries ≤
      2*QueryAccounting.orbitPotential (Reference d) (PermutationAction.orbit A) (PermutationAction.anchor A) +
      2*Fintype.card Q*total.Kinsertions := by
  induction h with
  | initial => simp [zero]
  | step previous source external execution ih =>
      have old := previous.invariants
      have next := (Run.step previous source external execution).invariants
      have hq := execution.query_paid old.1 next.1 (PermutationAction.orbit_transitive A)
        (PermutationAction.orbit_smul A) (PermutationAction.orbit_anchor A) old.2.2 external
      simp only [Reference] at ih
      simp only [advance,Reference,Nat.mul_add]
      omega

omit [Nonempty Q] in
theorem Run.work_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.closureWork ≤ 3*total.inputs +
      80*(Fintype.card (PermutationAction.Label A)+1)*total.retired ∧
    total.sweeps ≤ 3*Fintype.card Q*total.Kmergers := by
  induction h with
  | initial => simp [zero]
  | step previous source external execution ih =>
      have hc := execution.closure_paid previous.invariants.1.fold_wellFormed
      have hs := execution.sweep_paid
      simp only [Nat.mul_add] at ih hc hs
      simp only [advance,Nat.mul_add]
      omega

omit [Nonempty Q] in
theorem Run.scan_accounting {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q} {total : Totals}
    (h : Run A d p total) :
    total.Kscan ≤ total.Kinsertions*(Fintype.card (PermutationAction.OrbitIndex A)+total.Kinsertions) ∧
    total.Gscan ≤ 4*Fintype.card Q*total.Kmergers := by
  induction h with
  | initial => simp [zero]
  | @step d d' p p' total s t pairs visits pops w previous source external execution ih =>
      have he := previous.graph_accounting.1
      have hedge : d.edges.length ≤ 3*Fintype.card Q := by omega
      have hKi : total.Kinsertions*(Fintype.card (PermutationAction.OrbitIndex A)+total.Kinsertions) ≤
          total.Kinsertions*(Fintype.card (PermutationAction.OrbitIndex A)+total.Kinsertions+
            ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t) :=
        Nat.mul_le_mul_left _ (by omega)
      have hG := Nat.mul_le_mul_left
        (ComponentMaintenance.Kmergers (PermutationAction.orbit A) d s t)
        (show Fintype.card Q+d.edges.length ≤ 4*Fintype.card Q by omega)
      simp only [advance]
      constructor
      · nlinarith [ih.1]
      · nlinarith [ih.2]

omit [Nonempty Q] in
/-- Every uninstrumented recognition execution has a realization by the
actual parent writes, endpoint recursion and closure operation counters. -/
theorem realize_recognition {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (h : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops) :
    ∃ p total, Run A d p total ∧ total.updates = updates ∧
      total.outgoingVisits = visits ∧ total.outgoingPops = pops := by
  induction h with
  | initial => exact ⟨id,zero,Run.initial,rfl,rfl,rfl⟩
  | update previous chosen step hp ih =>
      obtain ⟨p,total,hm,hu,hv,hpops⟩ := ih
      obtain ⟨s,hc,he⟩ := previous.chosen_eligible chosen
      obtain ⟨p',w,hw⟩ := ComponentCosted.realize_update step p hm.invariants.2.1 hm.invariants.2.2
      refine ⟨p',_,Run.step hm he.sink he.external hw,?_,?_,?_⟩
      · simp only [advance,hu]
      · simp only [advance,hv]
      · simp only [advance,hpops]

end
end MaintenanceRun
end CompleteReachability
