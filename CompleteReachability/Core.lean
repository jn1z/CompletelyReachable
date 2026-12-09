import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Order.Minimal
import Mathlib.Order.WellFounded
import Lean.Elab.Tactic.Omega

/-!
# Finite-set foundations for complete reachability

Words act from left to right.  The results below concern arbitrary finite state
sets; the alphabet need not be finite.  In particular, they isolate the two
facts used by the recognition proof: full predecessors of largest unreachable
sets preserve cardinality, and a proper predecessor-closed family is unreachable.
-/

noncomputable section

namespace CompleteReachability

universe u v

structure Automaton (Q : Type u) (Alphabet : Type v) where
  step : Alphabet → Q → Q

variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

def image (A : Automaton Q Alphabet) (a : Alphabet) (S : Finset Q) : Finset Q :=
  S.image (A.step a)

def preimage (A : Automaton Q Alphabet) (a : Alphabet) (S : Finset Q) : Finset Q :=
  Finset.univ.filter (fun q => A.step a q ∈ S)

def excluded (A : Automaton Q Alphabet) (a : Alphabet) : Finset Q :=
  (image A a Finset.univ)ᶜ

def duplicate (A : Automaton Q Alphabet) (a : Alphabet) : Finset Q := by
  classical
  exact Finset.univ.filter
    (fun q => ∃ x y : Q, x ≠ y ∧ A.step a x = q ∧ A.step a y = q)

def evalWord (A : Automaton Q Alphabet) (S : Finset Q) (w : List Alphabet) : Finset Q :=
  w.foldl (fun T a => image A a T) S

def Reachable (A : Automaton Q Alphabet) (S : Finset Q) : Prop :=
  ∃ w : List Alphabet, evalWord A Finset.univ w = S

def CompletelyReachable (A : Automaton Q Alphabet) : Prop :=
  ∀ S : Finset Q, S.Nonempty → Reachable A S

structure MaxUnreachable (A : Automaton Q Alphabet) (W : Finset Q) : Prop where
  nonempty : W.Nonempty
  not_reachable : ¬ Reachable A W
  max_card : ∀ S : Finset Q,
    S.Nonempty → ¬ Reachable A S → S.card ≤ W.card

omit [Fintype Q] in
@[simp] theorem mem_image (A : Automaton Q Alphabet) (a : Alphabet) (S : Finset Q) (q : Q) :
    q ∈ image A a S ↔ ∃ p ∈ S, A.step a p = q :=
  Finset.mem_image

@[simp] theorem mem_preimage (A : Automaton Q Alphabet) (a : Alphabet) (S : Finset Q) (q : Q) :
    q ∈ preimage A a S ↔ A.step a q ∈ S := by
  simp only [preimage, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_excluded (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ excluded A a ↔ q ∉ image A a Finset.univ := by
  simp only [excluded, Finset.mem_compl]

@[simp] theorem mem_duplicate (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ duplicate A a ↔
      ∃ x y : Q, x ≠ y ∧ A.step a x = q ∧ A.step a y = q := by
  classical
  simp only [duplicate, Finset.mem_filter, Finset.mem_univ, true_and]

theorem excluded_nonempty_of_mem_duplicate {A : Automaton Q Alphabet} {a : Alphabet} {d : Q}
    (hd : d ∈ duplicate A a) : (excluded A a).Nonempty := by
  classical
  rcases (mem_duplicate A a d).mp hd with ⟨x, y, hxy, hx, hy⟩
  have hnsurj : ¬ Function.Surjective (A.step a) := fun hs =>
    hxy (Finite.injective_iff_surjective.mpr hs (hx.trans hy.symm))
  simpa only [Function.Surjective, not_forall, not_exists, Finset.Nonempty,
    mem_excluded, mem_image, Finset.mem_univ, true_and] using hnsurj

omit [Fintype Q] in
@[simp] theorem evalWord_nil (A : Automaton Q Alphabet) (S : Finset Q) :
    evalWord A S [] = S := rfl

omit [Fintype Q] in
@[simp] theorem evalWord_cons (A : Automaton Q Alphabet) (S : Finset Q)
    (a : Alphabet) (w : List Alphabet) :
    evalWord A S (a :: w) = evalWord A (image A a S) w := rfl

omit [Fintype Q] in
theorem evalWord_append (A : Automaton Q Alphabet) (S : Finset Q) (u v : List Alphabet) :
    evalWord A S (u ++ v) = evalWord A (evalWord A S u) v :=
  List.foldl_append

omit [Fintype Q] in
theorem evalWord_image (A : Automaton Q Alphabet) (S : Finset Q) (w : List Alphabet) :
    evalWord A S w = S.image (fun q => w.foldl (fun p a => A.step a p) q) := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
      rw [evalWord_cons, ih]
      simp only [image, Finset.image_image, Function.comp_def, List.foldl_cons]

theorem reachable_univ (A : Automaton Q Alphabet) : Reachable A Finset.univ :=
  ⟨[], rfl⟩

/-- Appending a word preserves reachability of the current image. -/
theorem reachable_evalWord {A : Automaton Q Alphabet} {S : Finset Q}
    (hS : Reachable A S) (w : List Alphabet) : Reachable A (evalWord A S w) := by
  obtain ⟨v, hv⟩ := hS
  exact ⟨v ++ w, by rw [evalWord_append, hv]⟩

theorem reachable_image {A : Automaton Q Alphabet} {S : Finset Q}
    (hS : Reachable A S) (a : Alphabet) : Reachable A (image A a S) :=
  reachable_evalWord hS [a]

theorem MaxUnreachable.ne_univ {A : Automaton Q Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) : W ≠ Finset.univ := by
  intro h
  apply hW.not_reachable
  rw [h]
  exact reachable_univ A

theorem MaxUnreachable.card_eq {A : Automaton Q Alphabet} {U V : Finset Q}
    (hU : MaxUnreachable A U) (hV : MaxUnreachable A V) : U.card = V.card :=
  Nat.le_antisymm (hV.max_card _ hU.nonempty hU.not_reachable)
    (hU.max_card _ hV.nonempty hV.not_reachable)

theorem exists_maxUnreachable (A : Automaton Q Alphabet) (h : ¬ CompletelyReachable A) :
    ∃ W : Finset Q, MaxUnreachable A W := by
  classical
  let B : Set (Finset Q) := {S | S.Nonempty ∧ ¬ Reachable A S}
  have hB : B.Nonempty := by
    by_contra hB
    apply h
    intro S hS
    by_contra hn
    exact hB ⟨S, hS, hn⟩
  obtain ⟨W, hW, hmax⟩ := Set.exists_max_image B Finset.card B.toFinite hB
  exact ⟨W, hW.1, hW.2, fun S hS hn => hmax S ⟨hS, hn⟩⟩

theorem image_preimage_of_disjoint {A : Automaton Q Alphabet} {a : Alphabet} {S : Finset Q}
    (havoid : Disjoint (excluded A a) S) :
    image A a (preimage A a S) = S := by
  change (Finset.univ.filter fun q => A.step a q ∈ S).image (A.step a) = S
  rw [← Finset.filter_image (p := fun q => q ∈ S)]
  exact Finset.filter_mem_eq_of_subset (disjoint_compl_left_iff.mp havoid)

@[simp] theorem preimage_compl (A : Automaton Q Alphabet) (a : Alphabet) (S : Finset Q) :
    preimage A a Sᶜ = (preimage A a S)ᶜ := by
  apply Finset.ext
  intro q
  simp only [mem_preimage, Finset.mem_compl]

/-- A set containing the excluded states cannot grow under a full preimage. -/
theorem card_preimage_le_of_excluded_subset
    {A : Automaton Q Alphabet} {a : Alphabet} {V : Finset Q}
    (hE : excluded A a ⊆ V) : (preimage A a V).card ≤ V.card := by
  have himage := image_preimage_of_disjoint (disjoint_compl_right_iff.mpr hE)
  have hle : Vᶜ.card ≤ (preimage A a Vᶜ).card :=
    (congrArg Finset.card himage).symm.le.trans Finset.card_image_le
  rw [preimage_compl] at hle
  have hleft := Finset.card_add_card_compl V
  have hright := Finset.card_add_card_compl (preimage A a V)
  omega

/-- The maximal-preimage argument applies to any map preserving reachability,
including both letter maps and the action of an arbitrary input word. -/
theorem MaxUnreachable.preimage_of_preserves_reachable {A : Automaton Q Alphabet}
    {W : Finset Q} (hW : MaxUnreachable A W) {f : Q → Q}
    (hreach : ∀ S, Reachable A S → Reachable A (S.image f))
    (hsub : W ⊆ Finset.univ.image f) :
    MaxUnreachable A (Finset.univ.filter (fun q => f q ∈ W)) := by
  let P := Finset.univ.filter (fun q => f q ∈ W)
  have himage : P.image f = W := by
    dsimp [P]
    rw [← Finset.filter_image (p := fun q => q ∈ W)]
    exact Finset.filter_mem_eq_of_subset hsub
  have hpne : P.Nonempty := Finset.image_nonempty.mp (himage.symm ▸ hW.nonempty)
  have hpnot : ¬ Reachable A P := by
    intro hp
    exact hW.not_reachable (himage ▸ hreach P hp)
  have hcard : W.card ≤ P.card :=
    (congrArg Finset.card himage).symm.le.trans Finset.card_image_le
  exact ⟨hpne, hpnot, fun S hS hn => (hW.max_card S hS hn).trans hcard⟩

theorem MaxUnreachable.injOn_preimage {A : Automaton Q Alphabet}
    {W : Finset Q} (hW : MaxUnreachable A W) {f : Q → Q}
    (hreach : ∀ S, Reachable A S → Reachable A (S.image f))
    (hsub : W ⊆ Finset.univ.image f) : Set.InjOn f {q | f q ∈ W} := by
  have hpre := hW.preimage_of_preserves_reachable hreach hsub
  have himage : (Finset.univ.filter (fun q => f q ∈ W)).image f = W := by
    rw [← Finset.filter_image (p := fun q => q ∈ W)]
    exact Finset.filter_mem_eq_of_subset hsub
  have hcard : ((Finset.univ.filter (fun q => f q ∈ W)).image f).card =
      (Finset.univ.filter (fun q => f q ∈ W)).card := by rw [himage, hpre.card_eq hW]
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    (Finset.injOn_of_card_image_eq hcard)

theorem MaxUnreachable.preimage {A : Automaton Q Alphabet} {a : Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) (havoid : Disjoint (excluded A a) W) :
    MaxUnreachable A (CompleteReachability.preimage A a W) := by
  exact hW.preimage_of_preserves_reachable
    (fun _ h => reachable_image h a) (disjoint_compl_left_iff.mp havoid)

theorem MaxUnreachable.card_preimage {A : Automaton Q Alphabet} {a : Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) (havoid : Disjoint (excluded A a) W) :
    (CompleteReachability.preimage A a W).card = W.card :=
  (hW.preimage havoid).card_eq hW

theorem MaxUnreachable.unique_preimage {A : Automaton Q Alphabet} {a : Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) (havoid : Disjoint (excluded A a) W)
    {q : Q} (hq : q ∈ W) : ∃! p : Q, A.step a p = q := by
  have hinj := hW.injOn_preimage (f := A.step a)
    (fun _ h => reachable_image h a) (disjoint_compl_left_iff.mp havoid)
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ((disjoint_compl_left_iff.mp havoid) hq)
  exact ⟨p, hp, fun y hy => hinj (show A.step a y ∈ W from hy.symm ▸ hq)
    (show A.step a p ∈ W from hp.symm ▸ hq) (hy.trans hp.symm)⟩

theorem MaxUnreachable.disjoint_duplicate {A : Automaton Q Alphabet} {a : Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) (havoid : Disjoint (excluded A a) W) :
    Disjoint (duplicate A a) W := by
  apply Finset.disjoint_left.mpr
  intro q hqD hqW
  rcases (mem_duplicate A a q).mp hqD with ⟨x, y, hxy, hx, hy⟩
  rcases hW.unique_preimage havoid hqW with ⟨p, _, huniq⟩
  exact hxy ((huniq x hx).trans (huniq y hy).symm)

/-- Distinct maximum-cardinality unreachable sets cover the whole state set.
Consequently their complements are disjoint, independently of how an algorithm
finds or represents them. -/
theorem MaxUnreachable.union_eq_univ {A : Automaton Q Alphabet} {U V : Finset Q}
    (hU : MaxUnreachable A U) (hV : MaxUnreachable A V) (hne : U ≠ V) :
    U ∪ V = Finset.univ := by
  have hcard := hU.card_eq hV
  have hlt : U.card < (U ∪ V).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro heq
    have hsub : V ⊆ U := heq ▸ Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hreach : Reachable A (U ∪ V) := by
    by_contra hn
    have hle := hU.max_card (U ∪ V) (hU.nonempty.mono Finset.subset_union_left) hn
    omega
  obtain ⟨w, hw⟩ := hreach
  let f := fun q => w.foldl (fun p a => A.step a p) q
  have himage : Finset.univ.image f = U ∪ V := (evalWord_image A _ w).symm.trans hw
  have hpres : ∀ S, Reachable A S → Reachable A (S.image f) :=
    fun S hS => (evalWord_image A S w) ▸ reachable_evalWord hS w
  have hinjU := hU.injOn_preimage hpres (himage.symm ▸ Finset.subset_union_left)
  have hinjV := hV.injOn_preimage hpres (himage.symm ▸ Finset.subset_union_right)
  have hf : Function.Injective f := by
    intro x y hxy
    have hmem : f x ∈ U ∪ V := himage ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    rcases Finset.mem_union.mp hmem with hx | hx
    · exact hinjU hx (show f y ∈ U from hxy ▸ hx) hxy
    · exact hinjV hx (show f y ∈ V from hxy ▸ hx) hxy
  rw [← himage]
  exact Finset.image_univ_of_surjective (Finite.surjective_of_injective hf)

theorem predecessor_eq_preimage {A : Automaton Q Alphabet} {a : Alphabet} {S T : Finset Q}
    (h : image A a T = S) (hcard : (preimage A a S).card = S.card) :
    T = preimage A a S := by
  have hsubset : T ⊆ preimage A a S := by
    intro p hp
    apply (mem_preimage A a S p).mpr
    rw [← h]
    exact (mem_image A a T (A.step a p)).mpr ⟨p, hp, rfl⟩
  have hle : S.card ≤ T.card := by
    rw [← h]
    exact Finset.card_image_le
  exact Finset.eq_of_subset_of_card_le hsubset (hcard.le.trans hle)

theorem card_preimage_eq_of_excluded_duplicate_subset
    {A : Automaton Q Alphabet} {a : Alphabet} {V : Finset Q}
    (hE : excluded A a ⊆ V) (hD : duplicate A a ⊆ V) :
    (preimage A a V).card = V.card := by
  classical
  have himage := image_preimage_of_disjoint (disjoint_compl_right_iff.mpr hE)
  have hinj : Set.InjOn (A.step a) (↑(preimage A a Vᶜ) : Set Q) := by
    intro x hx y hy hxy
    by_contra hne
    have hd : A.step a x ∈ duplicate A a := by
      apply (mem_duplicate A a (A.step a x)).mpr
      exact ⟨x, y, hne, rfl, hxy.symm⟩
    have hxc : A.step a x ∈ Vᶜ := (mem_preimage A a Vᶜ x).mp hx
    exact (Finset.mem_compl.mp hxc) (hD hd)
  have hcard : (image A a (preimage A a Vᶜ)).card = (preimage A a Vᶜ).card :=
    Finset.card_image_of_injOn hinj
  rw [himage, preimage_compl] at hcard
  have hleft := Finset.card_add_card_compl V
  have hright := Finset.card_add_card_compl (preimage A a V)
  omega

/-- A family of proper sets that contains every letter predecessor of each of
its members contains no reachable set. -/
theorem unreachable_of_predecessor_closed (A : Automaton Q Alphabet)
    (F : Finset Q → Prop)
    (hproper : ∀ S, F S → S ≠ Finset.univ)
    (hpred : ∀ a S T, F S → image A a T = S → F T) :
    ∀ S, F S → ¬ Reachable A S := by
  have back : ∀ (w : List Alphabet) (T : Finset Q), F (evalWord A T w) → F T := by
    intro w
    induction w with
    | nil =>
        intro T hT
        exact hT
    | cons a w ih =>
        intro T hT
        exact hpred a (image A a T) T (ih (image A a T) hT) rfl
  rintro S hS ⟨w, rfl⟩
  exact hproper Finset.univ (back w Finset.univ hS) rfl

/-- Every nonempty minimum-cardinality member of an applicable-preimage-closed
family has an unreachable complement. Only its minimum layer needs equal sizes. -/
theorem minimum_compl_unreachable_of_preimage_closed
    (A : Automaton Q Alphabet) (F : Finset Q → Prop)
    (hpre : ∀ a C, F C → excluded A a ⊆ C → F (preimage A a C))
    {B : Finset Q} (hB : F B) (hne : B.Nonempty)
    (hmin : ∀ C, F C → B.card ≤ C.card) : ¬ Reachable A Bᶜ := by
  have hproper : ∀ S : Finset Q, F Sᶜ ∧ Sᶜ.card = B.card → S ≠ Finset.univ := by
    intro S hS heq
    have hzero := hS.2
    rw [heq, Finset.compl_univ, Finset.card_empty] at hzero
    exact (Finset.card_pos.mpr hne).ne hzero
  have hpred : ∀ a S T, F Sᶜ ∧ Sᶜ.card = B.card → image A a T = S →
      F Tᶜ ∧ Tᶜ.card = B.card := by
    intro a S T hS himage
    have hE : excluded A a ⊆ Sᶜ := by
      apply Finset.compl_subset_compl.mpr
      rw [← himage]
      exact Finset.image_subset_image (Finset.subset_univ T)
    have hP := hpre a Sᶜ hS.1 hE
    have hcc : (preimage A a Sᶜ).card = Sᶜ.card :=
      Nat.le_antisymm (card_preimage_le_of_excluded_subset hE)
        (hS.2.le.trans (hmin _ hP))
    have hsize := hcc.trans hS.2
    rw [preimage_compl] at hcc hsize
    have hsumS := Finset.card_add_card_compl S
    have hsumP := Finset.card_add_card_compl (preimage A a S)
    have hcardPre : (preimage A a S).card = S.card := by omega
    have hT : T = preimage A a S := predecessor_eq_preimage himage hcardPre
    rw [hT]
    exact ⟨by simpa only [preimage_compl] using hP, hsize⟩
  apply unreachable_of_predecessor_closed A
    (fun S => F Sᶜ ∧ Sᶜ.card = B.card) hproper hpred Bᶜ
  simpa only [compl_compl] using (show F B ∧ B.card = B.card from ⟨hB, rfl⟩)

/-- Equal positive sizes make every member a minimum member. -/
theorem compl_unreachable_of_preimage_closed (A : Automaton Q Alphabet)
    (F : Finset Q → Prop) {k : ℕ} (hk : 0 < k)
    (hcard : ∀ C, F C → C.card = k)
    (hpre : ∀ a C, F C → excluded A a ⊆ C → F (preimage A a C))
    {B : Finset Q} (hB : F B) : ¬ Reachable A Bᶜ :=
  minimum_compl_unreachable_of_preimage_closed A F hpre hB
    (Finset.card_pos.mp ((hcard B hB).symm ▸ hk))
    (fun C hC => ((hcard B hB).trans (hcard C hC).symm).le)

end CompleteReachability
