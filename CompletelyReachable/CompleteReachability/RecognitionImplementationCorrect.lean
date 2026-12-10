import CompleteReachability.RecognitionImplementation
import CompleteReachability.ComponentUpdateCorrect
import CompleteReachability.FiniteProgress

/-!
# Total correctness of the concrete recognizer

This file constructs terminating runs of the combined operational algorithms.
Reachability/counter/Ready assertions, the sparse component invariant, safe
reference edges, and the update bound are all derived from those runs.
-/

namespace CompleteReachability
namespace RecognitionImplementation

open SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

theorem Run.valid_settled {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    Valid d ∧ Settled A pick dup (adjacency d) rows := by
  induction h with
  | initial hp =>
      exact ⟨ComponentMaintenance.initial_invariant _ _, initial_settled hp⟩
  | update previous chosen step hp ih =>
      obtain ⟨s,hc,he⟩ := ih.2.choice_sound (fun a _ => flags_correct ih.1 a) chosen
      have hsink := he.sink
      rw [adjacency_graph] at hsink
      have hnext := ComponentMaintenance.Update.preserves
        (PermutationAction.generator A) (PermutationAction.generators_generate A)
        (fun _ _ => rfl) step ih.1 (PermutationAction.orbit_transitive A)
        (PermutationAction.orbit_smul A) hsink
      exact ⟨hnext, ih.2.refresh (update_batch step) hp⟩

theorem Run.chosen_eligible {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops)
    {a : Alphabet} {t : Q} (chosen : choice A rows (flags pick d) = some (a,t)) :
    ∃ s, DraftV30.Candidate A pick dup (ComponentMaintenance.graph d) s t a ∧
      DraftV30.Eligible A pick (ComponentMaintenance.graph d) s t a := by
  obtain ⟨hv,hs⟩ := h.valid_settled
  simpa only [adjacency_graph] using
    hs.choice_sound (fun a _ => flags_correct hv a) chosen

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem initial_reference_sound (A : Automaton Q Alphabet) :
    GraphSound A (Reference (initialData A)) := by
  intro x y hxy
  obtain ⟨g,s,t,hst,_,_⟩ := hxy
  simp [ComponentMaintenance.selectedGraph, initialData, ComponentMaintenance.initialData] at hst

theorem update_reference_sound {A : Automaton Q Alphabet} {d d' : Data A} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ} (step : Update d s t d' pairs visits pops)
    (hH : GraphSound A (Reference d)) (hsafe : EdgeSound A s t) :
    GraphSound A (Reference d') := by
  change GraphSound A
    (ComponentMaintenance.reference (Γ := PermutationAction.ActionGroup A) d')
  rw [step.reference (Γ := PermutationAction.ActionGroup A)]
  intro x y hxy
  rcases hxy with hold | ⟨g,rfl,rfl⟩
  · exact hH hold
  · exact PermutationAction.safe_action_image g hsafe

theorem Run.reference_sound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    (hdup : DraftV30.ValidDuplicateChoice A dup)
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    GraphSound A (Reference d) := by
  induction h with
  | initial => exact initial_reference_sound A
  | update previous chosen step _ ih =>
      obtain ⟨s,hc,he⟩ := previous.chosen_eligible chosen
      have hG := DraftV30.graphSound_of_paths ih previous.valid_settled.1.edge_paths
      exact update_reference_sound step ih (DraftV30.eligible_implication_safe hdup hG hc he)

theorem Run.graph_sound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    (hdup : DraftV30.ValidDuplicateChoice A dup)
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    GraphSound A (ComponentMaintenance.graph d) :=
  DraftV30.graphSound_of_paths (h.reference_sound hdup) h.valid_settled.1.edge_paths

variable [Nonempty Q]

omit [Nonempty Q] in
theorem Run.potential_accounting {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    updates + graphPotential (ComponentMaintenance.graph d) ≤ 2 * Fintype.card Q := by
  induction h with
  | initial => simpa using graphPotential_le (ComponentMaintenance.graph (initialData A))
  | update previous chosen step hp ih =>
      obtain ⟨s,hc,he⟩ := previous.chosen_eligible chosen
      have hnext := (Run.update previous chosen step hp).valid_settled.1
      have hlt := graphPotential_strict_path step.extends he.sink he.external
        (step.current_path hnext)
      omega

theorem Run.update_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    updates + 2 ≤ 2 * Fintype.card Q := by
  have hp := h.potential_accounting
  have hlo := graphPotential_ge_two (ComponentMaintenance.graph d)
  omega

theorem Run.linear_scheduler_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    (∑ a ∈ singulars A, (ledger a).work) ≤
      (singulars A).card * (4 * Fintype.card Q + 7 * d.edges.length) := by
  have hu := h.update_bound
  apply h.scheduler_bounds.1.trans
  exact Nat.mul_le_mul_left _ (by omega)

theorem Run.correct_at_halt {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    (hchoice : ValidChoice A pick) (hdup : DraftV30.ValidDuplicateChoice A dup)
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops)
    (hhalt : choice A rows (flags pick d) = none) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path (ComponentMaintenance.graph d) x y) ∧
    (∀ W : Finset Q, MaxUnreachable A W ↔
      W.Nonempty ∧ MinimumSink (ComponentMaintenance.graph d) Wᶜ) := by
  obtain ⟨hv,hs⟩ := h.valid_settled
  have hterm := (hs.choice_none_iff (fun a _ => flags_correct hv a)).mp hhalt
  rw [adjacency_graph] at hterm
  exact DraftV30.terminal_correct_of_graph_invariant hchoice hdup hterm
    (h.reference_sound hdup) hv.edge_paths hv.same_sinks
    (imageGraph_letter_invariant A (ComponentMaintenance.selectedGraph d))

omit [Nonempty Q] in
/-- An arbitrary reachable checkpoint gives existence of an actual halted
run. Progress uses terminating component/scheduler loops, while the already
proved bound on every finite run rules out an infinite update sequence. -/
theorem Run.extend_to_halt {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → Row Q} {updates outgoingVisits outgoingPops : ℕ}
    {ledger : Alphabet → Ledger} (h : Run A pick dup d rows updates ledger outgoingVisits outgoingPops) :
    ∃ final finalRows count finalLedger visits pops,
      Run A pick dup final finalRows count finalLedger visits pops ∧
      choice A finalRows (flags pick final) = none := by
  let P : ℕ → Prop := fun count => ∃ d rows ledger visits pops,
    Run A pick dup d rows count ledger visits pops
  have hb : ∀ count, P count → count ≤ 2 * Fintype.card Q := by
    rintro count ⟨d,rows,ledger,visits,pops,hr⟩
    exact (Nat.le_add_right _ _).trans hr.potential_accounting
  obtain ⟨count,⟨d,rows,ledger,visits,pops,hr⟩,hlast⟩ :=
    exists_last_of_bounded (show P updates from ⟨d,rows,ledger,outgoingVisits,outgoingPops,h⟩) hb
  refine ⟨d,rows,count,ledger,visits,pops,hr,?_⟩
  cases chosen : choice A rows (flags pick d) with
  | none => rfl
  | some selected =>
      obtain ⟨a,t⟩ := selected
      obtain ⟨d',pairs,newVisits,newPops,step⟩ := ComponentMaintenance.update_exists
        (PermutationAction.letterPerm A) (PermutationAction.orbit A) d
        hr.valid_settled.1.fold_wellFormed (pick a) t
      obtain ⟨raw,work,hpass⟩ := pass_exists A pick (adjacency d') pairs rows
      have next := Run.update hr chosen step hpass
      exact False.elim (hlast ⟨d',_,_,_,_,next⟩)

omit [Nonempty Q] in
theorem terminal_run_exists (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) :
    ∃ d rows updates ledger outgoingVisits outgoingPops,
      Run A pick dup d rows updates ledger outgoingVisits outgoingPops ∧
      choice A rows (flags pick d) = none := by
  obtain ⟨rows,ledger,h⟩ := initial_run_exists A pick dup
  exact h.extend_to_halt

/-- A fully concrete recognition run, with existence, decision correctness,
the exact maximal-unreachable family, linear-size certificates, and the actual
update/scheduler accounting obtained from its instruction trace. -/
theorem complete_verification (A : Automaton Q Alphabet) :
    ∃ pick dup d rows updates ledger outgoingVisits outgoingPops,
      ValidChoice A pick ∧ DraftV30.ValidDuplicateChoice A dup ∧
      Run A pick dup d rows updates ledger outgoingVisits outgoingPops ∧
      choice A rows (flags pick d) = none ∧
      (CompletelyReachable A ↔ ∀ x y : Q, Path (ComponentMaintenance.graph d) x y) ∧
      (∀ W : Finset Q, MaxUnreachable A W ↔
        W.Nonempty ∧ MinimumSink (ComponentMaintenance.graph d) Wᶜ) ∧
      (∑ C ∈ minimumSinks (ComponentMaintenance.graph d), C.card) ≤ Fintype.card Q ∧
      updates + 2 ≤ 2 * Fintype.card Q ∧
      (∑ a ∈ singulars A, (ledger a).work) ≤
        (singulars A).card * (4 * Fintype.card Q + 7 * d.edges.length) := by
  obtain ⟨pick,hpick⟩ := exists_validChoice A
  obtain ⟨dup,hdup⟩ := DraftV30.exists_validDuplicateChoice A
  obtain ⟨d,rows,updates,ledger,visits,pops,hr,hh⟩ := terminal_run_exists A pick dup
  obtain ⟨hd,hcert⟩ := hr.correct_at_halt hpick hdup hh
  exact ⟨pick,dup,d,rows,updates,ledger,visits,pops,hpick,hdup,hr,hh,hd,hcert,
    minimumSinks_total_card_le _,hr.update_bound,hr.linear_scheduler_bound⟩

end
end RecognitionImplementation
end CompleteReachability
