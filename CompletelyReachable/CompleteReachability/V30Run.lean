import CompleteReachability.DraftV30
import CompleteReachability.GraphBounds
import CompleteReachability.FiniteProgress

/-!
# Existence and termination of the mathematical scheme

For this specification the graph contains all permutation images explicitly.
It uses the singular-letter candidate rules of the paper, applied to this
dense graph. The sparse implementation has a different stored graph and must
establish the hypotheses of `terminal_correct_of_graph_invariant`; no literal
step-by-step equivalence with this dense run is claimed. No linear-time claim
is made about the saturated graph representation used in this file.
-/

namespace CompleteReachability
namespace DraftV30

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

/-- The least graph containing `G` and closed under permutation letters. -/
inductive Saturation (A : Automaton Q Alphabet) (G : Graph Q) : Q → Q → Prop
  | base {x y : Q} (edge : G x y) : Saturation A G x y
  | image {x y : Q} (edge : Saturation A G x y) (a : Alphabet)
      (permutation : excluded A a = ∅) :
      Saturation A G (A.step a x) (A.step a y)

theorem saturation_sound {A : Automaton Q Alphabet} {G : Graph Q}
    (hsafe : GraphSound A G) : GraphSound A (Saturation A G) := by
  intro x y h
  induction h with
  | base hedge => exact hsafe hedge
  | image _ a ha ih => exact safe_permutation_image ha ih

/-- Add the selected implication and all its permutation images. -/
def augment (A : Automaton Q Alphabet) (G : Graph Q) (s t : Q) : Graph Q :=
  Saturation A (fun x y => G x y ∨ (x = s ∧ y = t))

theorem augment_extends (A : Automaton Q Alphabet) (G : Graph Q) (s t : Q) :
    GraphExtends G (augment A G s t) := fun _ _ h => .base (Or.inl h)

theorem augment_edge (A : Automaton Q Alphabet) (G : Graph Q) (s t : Q) :
    augment A G s t s t := .base (Or.inr ⟨rfl, rfl⟩)

theorem augment_sound {A : Automaton Q Alphabet} {G : Graph Q} {s t : Q}
    (hG : GraphSound A G) (hst : EdgeSound A s t) : GraphSound A (augment A G s t) := by
  apply saturation_sound
  intro x y h
  rcases h with h | ⟨rfl, rfl⟩
  · exact hG h
  · exact hst

def PermutationInvariant (A : Automaton Q Alphabet) (G : Graph Q) : Prop :=
  ∀ a, excluded A a = ∅ → ∀ x y, G x y → G (A.step a x) (A.step a y)

theorem augment_invariant (A : Automaton Q Alphabet) (G : Graph Q) (s t : Q) :
    PermutationInvariant A (augment A G s t) :=
  fun a ha _ _ h => .image h a ha

/-- A run of the mathematical scheme, with exactly one initial duplicate and
with no candidates for permutation letters. -/
inductive SchemeRun (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) :
    ℕ → Graph Q → Prop
  | start : SchemeRun A pick dup 0 (fun _ _ => False)
  | accept {k : ℕ} {G : Graph Q} {s t : Q} {a : Alphabet}
      (previous : SchemeRun A pick dup k G)
      (candidate : Candidate A pick dup G s t a)
      (eligible : Eligible A pick G s t a) :
      SchemeRun A pick dup (k + 1) (augment A G (pick a) t)

theorem SchemeRun.sound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    (hdup : ValidDuplicateChoice A dup) {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) : GraphSound A G := by
  induction hrun with
  | start => exact fun _ _ h => False.elim h
  | accept previous hc he ih =>
      exact augment_sound ih (eligible_implication_safe hdup ih hc he)

theorem SchemeRun.permutationInvariant {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) : PermutationInvariant A G := by
  cases hrun with
  | start => exact fun _ _ _ _ h => False.elim h
  | accept => exact augment_invariant _ _ _ _

theorem SchemeRun.permutationSinkClosure {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) : PermutationSinkClosure A G :=
  permutationSinkClosure_of_same_sinks (fun _ => Iff.rfl) hrun.permutationInvariant

variable [Nonempty Q]

omit [Nonempty Q] in
theorem SchemeRun.potential_bound {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) :
    k + graphPotential G ≤ 2 * Fintype.card Q := by
  induction hrun with
  | start => simpa using graphPotential_le (fun _ _ : Q => False)
  | @accept k G s t a previous hc he ih =>
      have hlt := graphPotential_strict (augment_extends A G (pick a) t)
        he.sink he.external (augment_edge A G (pick a) t)
      omega

/-- The sharp finite update bound, independent of a chosen schedule. -/
theorem SchemeRun.updates_le {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) : k + 2 ≤ 2 * Fintype.card Q := by
  have hp := hrun.potential_bound
  have hl := graphPotential_ge_two G
  omega

omit [Nonempty Q] in
/-- The finite-run bound and the actual next-step constructor give termination. -/
theorem exists_terminal_scheme_extension {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {k : ℕ} {G : Graph Q}
    (hrun : SchemeRun A pick dup k G) :
    ∃ l H, k ≤ l ∧ SchemeRun A pick dup l H ∧ Terminal A pick dup H := by
  classical
  let P : ℕ → Prop := fun l => ∃ H, k ≤ l ∧ SchemeRun A pick dup l H
  have hb : ∀ l, P l → l ≤ 2 * Fintype.card Q := by
    rintro l ⟨H, _, hr⟩
    exact (Nat.le_add_right _ _).trans hr.potential_bound
  obtain ⟨l,⟨H,hkl,hr⟩,hlast⟩ := exists_last_of_bounded (show P k from ⟨G,le_rfl,hrun⟩) hb
  refine ⟨l,H,hkl,hr,?_⟩
  intro s t a hc he
  exact hlast ⟨augment A H (pick a) t, Nat.le_succ_of_le hkl, SchemeRun.accept hr hc he⟩

/-- A complete, assumption-free correctness endpoint for the current
mathematical scheme, including existence, termination, and exact certificates. -/
theorem exists_correct_terminal_scheme (A : Automaton Q Alphabet) :
    ∃ (pick dup : Alphabet → Q) (k : ℕ) (G : Graph Q),
      ValidChoice A pick ∧ ValidDuplicateChoice A dup ∧
      SchemeRun A pick dup k G ∧ Terminal A pick dup G ∧
      k + 2 ≤ 2 * Fintype.card Q ∧
      (CompletelyReachable A ↔ ∀ x y : Q, Path G x y) ∧
      (∀ W : Finset Q, MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) := by
  obtain ⟨pick, hpick⟩ := exists_validChoice A
  obtain ⟨dup, hdup⟩ := exists_validDuplicateChoice A
  obtain ⟨k, G, _, hrun, hterm⟩ := exists_terminal_scheme_extension
    (SchemeRun.start : SchemeRun A pick dup 0 (fun _ _ => False))
  obtain ⟨hdecision, hcert⟩ := terminal_correct hpick hdup (hrun.sound hdup)
    hterm hrun.permutationSinkClosure
  exact ⟨pick, dup, k, G, hpick, hdup, hrun, hterm, hrun.updates_le, hdecision, hcert⟩

end DraftV30
end CompleteReachability
