import CompleteReachability.Worklist
import CompleteReachability.FiniteProgress

/-!
# Accounting and termination of pending-candidate runs

Every handled candidate is removed once; each accepted edge generates exactly
one new candidate per letter. A finite edge set therefore gives a finite bound
on the number of handled candidates, including discarded internal targets.
This termination proof does not use the sharper operation count of the draft.
-/

namespace CompleteReachability

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Alphabet]

@[simp] theorem imageCandidates_length (A : Automaton Q Alphabet) (s t : Q) :
    (imageCandidates A s t).length = Fintype.card Alphabet := by
  simp [imageCandidates]

variable [Fintype Q] [DecidableEq Q]

/-- Generated records equal pending records plus records already handled. -/
theorem PendingRun.accounting {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {k : ℕ} {E : Edges Q} {pending : List (PendingCandidate Q Alphabet)}
    (h : PendingRun A pick k E pending) :
    pending.length + k =
      (initialCandidates A pick).length + Fintype.card Alphabet * E.card := by
  induction h with
  | start => simp
  | @discard k E left right c previous ready internal ih =>
      simp only [List.length_append, List.length_cons] at ih ⊢
      omega
  | @accept k E left right c u previous step representative ih =>
      have hcard := step.representative_card_insert representative
      simp only [List.length_append, List.length_cons] at ih
      simp only [List.length_append, imageCandidates_length, hcard,
        Nat.mul_add, Nat.mul_one]
      omega

/-- A finite bound sufficient for termination, without a sharp edge bound. -/
theorem PendingRun.processed_le {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {k : ℕ} {E : Edges Q} {pending : List (PendingCandidate Q Alphabet)}
    (h : PendingRun A pick k E pending) :
    k ≤ (initialCandidates A pick).length +
      Fintype.card Alphabet * Fintype.card (Q × Q) := by
  have haccount := h.accounting
  have hcard := Nat.mul_le_mul_left (Fintype.card Alphabet) (Finset.card_le_univ E)
  omega

/-- Every finite pending-candidate run has a terminal continuation. -/
theorem exists_terminal_pending_extension {A : Automaton Q Alphabet}
    {pick : Alphabet → Q} {k : ℕ} {E : Edges Q}
    {pending : List (PendingCandidate Q Alphabet)} (h : PendingRun A pick k E pending) :
    ∃ l F rest, k ≤ l ∧ E ⊆ F ∧
      PendingRun A pick l F rest ∧ PendingTerminal A F rest := by
  classical
  let P : ℕ → Prop := fun l => ∃ F rest,
    k ≤ l ∧ E ⊆ F ∧ PendingRun A pick l F rest
  have hb : ∀ l, P l → l ≤ (initialCandidates A pick).length +
      Fintype.card Alphabet * Fintype.card (Q × Q) := by
    rintro l ⟨F, rest, _, _, hr⟩
    exact hr.processed_le
  obtain ⟨l,⟨F,rest,hkl,hEF,hr⟩,hlast⟩ :=
    exists_last_of_bounded (show P k from ⟨E,pending,le_rfl,Finset.Subset.refl E,h⟩) hb
  refine ⟨l,F,rest,hkl,hEF,hr,?_⟩
  rintro ⟨c,hc,hready⟩
  apply hlast
  have hcand := hr.invariants.2.1 c hc
  obtain ⟨left,right,rfl,_⟩ := List.eq_append_cons_of_mem hc
  by_cases hinternal : c.target ∈ component (edgeGraph F) c.source
  · exact ⟨F, left ++ right, Nat.le_succ_of_le hkl, hEF,
      PendingRun.discard hr hready hinternal⟩
  · have hstep : Admissible A pick F c.source c.target c.letter :=
      ⟨hcand, hready.2, hready.1, hinternal⟩
    exact ⟨insert (c.source, c.target) F,
      (left ++ right) ++ imageCandidates A c.source c.target,
      Nat.le_succ_of_le hkl, hEF.trans (Finset.subset_insert _ _),
      PendingRun.accept hr hstep (mem_component_self (edgeGraph F) c.source)⟩

/-- The pending-candidate process has a terminating execution. -/
theorem exists_terminal_pending_run (A : Automaton Q Alphabet) (pick : Alphabet → Q) :
    ∃ k E pending, PendingRun A pick k E pending ∧ PendingTerminal A E pending := by
  obtain ⟨k, E, pending, _, _, hrun, hstop⟩ :=
    exists_terminal_pending_extension
      (PendingRun.start : PendingRun A pick 0 ∅ (initialCandidates A pick))
  exact ⟨k, E, pending, hrun, hstop⟩

/-- Every finite automaton has a terminal pending run with the stated decision
and the complete family of maximum unreachable sets. -/
theorem exists_correct_terminal_pending_run [Nonempty Q] (A : Automaton Q Alphabet) :
    ∃ (pick : Alphabet → Q) (k : ℕ) (E : Edges Q)
      (pending : List (PendingCandidate Q Alphabet)),
      ValidChoice A pick ∧ PendingRun A pick k E pending ∧ PendingTerminal A E pending ∧
      (CompletelyReachable A ↔ ∀ x y : Q, Path (edgeGraph E) x y) ∧
      (∀ W : Finset Q,
        MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink (edgeGraph E) Wᶜ) := by
  obtain ⟨pick, hchoice⟩ := exists_validChoice A
  obtain ⟨k, E, pending, hrun, hstop⟩ := exists_terminal_pending_run A pick
  obtain ⟨hdecision, hcertificates⟩ := pending_run_correct hchoice hrun hstop
  exact ⟨pick, k, E, pending, hchoice, hrun, hstop, hdecision, hcertificates⟩

end CompleteReachability
