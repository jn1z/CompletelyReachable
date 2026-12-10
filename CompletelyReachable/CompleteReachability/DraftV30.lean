import CompleteReachability.Correctness

/-!
# The mathematical recognition scheme

There is one initial duplicated target per singular letter and no candidates
for permutation letters.
The permutation condition in Theorem 5.3 is stated separately and is derived
below from a permutation-invariant graph with the same sink components.
-/

namespace CompleteReachability
namespace DraftV30

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

def ValidDuplicateChoice (A : Automaton Q Alphabet) (dup : Alphabet → Q) : Prop :=
  ∀ a, (excluded A a).Nonempty → dup a ∈ duplicate A a

theorem duplicate_nonempty_of_excluded_nonempty
    {A : Automaton Q Alphabet} {a : Alphabet}
    (hE : (excluded A a).Nonempty) : (duplicate A a).Nonempty := by
  classical
  by_contra hD
  have hinj : Function.Injective (A.step a) := by
    intro x y hxy
    by_contra hne
    apply hD
    exact ⟨A.step a x, (mem_duplicate A a _).mpr ⟨x, y, hne, rfl, hxy.symm⟩⟩
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj e
  exact (mem_excluded A a e).mp he
    ((mem_image A a Finset.univ e).mpr ⟨x, Finset.mem_univ x, hx⟩)

theorem exists_validDuplicateChoice [Nonempty Q] (A : Automaton Q Alphabet) :
    ∃ dup : Alphabet → Q, ValidDuplicateChoice A dup := by
  classical
  let dup : Alphabet → Q := fun a =>
    if h : (duplicate A a).Nonempty then h.choose else Classical.choice ‹Nonempty Q›
  refine ⟨dup, ?_⟩
  intro a ha
  have hd := duplicate_nonempty_of_excluded_nonempty ha
  simp only [dup, dite_eq_left hd]
  exact hd.choose_spec

/-- Section 5.2: one initial candidate and singular-letter images of stored edges. -/
inductive Candidate (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) (G : Graph Q) :
    Q → Q → Alphabet → Prop
  | initial (a : Alphabet) (ha : (excluded A a).Nonempty) :
      Candidate A pick dup G (pick a) (dup a) a
  | image {x y : Q} (hxy : G x y) (a : Alphabet)
      (ha : (excluded A a).Nonempty) :
      Candidate A pick dup G (A.step a x) (A.step a y) a

/-- The four conditions in (5), with the source component rooted at the chosen
excluded state as in the current draft. -/
structure Eligible (A : Automaton Q Alphabet) (pick : Alphabet → Q)
    (G : Graph Q) (s t : Q) (a : Alphabet) : Prop where
  source : s ∈ component G (pick a)
  external : t ∉ component G (pick a)
  excluded_subset : excluded A a ⊆ component G (pick a)
  sink : Sink G (component G (pick a))

def Terminal (A : Automaton Q Alphabet) (pick dup : Alphabet → Q) (G : Graph Q) : Prop :=
  ∀ s t a, Candidate A pick dup G s t a → ¬ Eligible A pick G s t a

theorem Candidate.previous {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Graph Q} (hdup : ValidDuplicateChoice A dup) {s t : Q} {a : Alphabet}
    (hc : Candidate A pick dup G s t a) :
    CompleteReachability.Candidate A pick G s t a := by
  cases hc with
  | initial a ha => exact .initial a ha (dup a) (hdup a ha)
  | image hxy a _ => exact .image hxy a

/-- Lemma 5.2: it is the implication from `e_a`, rather than necessarily from
the candidate source, that the component routine accepts. -/
theorem eligible_implication_safe {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {G : Graph Q}
    (hdup : ValidDuplicateChoice A dup) (hsafe : GraphSound A G)
    {s t : Q} {a : Alphabet} (hc : Candidate A pick dup G s t a)
    (he : Eligible A pick G s t a) : EdgeSound A (pick a) t := by
  have hcomp : component G s = component G (pick a) :=
    (component_eq_iff_mem.mpr he.source).symm
  have he' : CompleteReachability.Eligible A G s a := by
    simpa only [CompleteReachability.Eligible, hcomp] using he.excluded_subset
  apply representative_edge_sound hsafe (candidate_sound hsafe (hc.previous hdup) he')
  rw [hcomp]
  exact mem_component_self G (pick a)

theorem terminal_candidate {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Graph Q} (hchoice : ValidChoice A pick) (hterm : Terminal A pick dup G)
    {V : Finset Q} (hV : Sink G V) {s t : Q} {a : Alphabet}
    (ha : (excluded A a).Nonempty) (hc : Candidate A pick dup G s t a)
    (hs : s ∈ V) (hE : excluded A a ⊆ V) : t ∈ V := by
  classical
  by_contra ht
  have hcomp : component G (pick a) = V := hV.component_eq (hE (hchoice a ha))
  apply hterm s t a hc
  exact ⟨hcomp.symm ▸ hs, hcomp.symm ▸ ht, hcomp.symm ▸ hE, hcomp.symm ▸ hV⟩

/-- The weaker cardinality inequality that permits a single duplicated target. -/
theorem card_preimage_le_of_excluded_subset
    {A : Automaton Q Alphabet} {a : Alphabet} {V : Finset Q}
    (hE : excluded A a ⊆ V) : (preimage A a V).card ≤ V.card :=
  CompleteReachability.card_preimage_le_of_excluded_subset hE

omit [Fintype Q] [DecidableEq Q] in
/-- The size formulation of Lemma 3.3(i) used twice in Theorem 5.3. -/
theorem minimumSink_of_nonempty_closed_card_le {G : Graph Q} {U V : Finset Q}
    (hV : MinimumSink G V) (hU : U.Nonempty) (hclosed : Closed G U)
    (hcard : U.card ≤ V.card) : MinimumSink G U :=
  CompleteReachability.minimumSink_of_nonempty_closed_card_le hV hU hclosed hcard

/-- Singular-letter part of the terminal preimage argument in Theorem 5.3. -/
theorem terminal_singular_preimage {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {G : Graph Q}
    (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hterm : Terminal A pick dup G) {V : Finset Q} (hV : MinimumSink G V)
    {a : Alphabet} (ha : (excluded A a).Nonempty) (hE : excluded A a ⊆ V) :
    MinimumSink G (preimage A a V) := by
  have hd : dup a ∈ V := terminal_candidate hchoice hterm hV.1 ha
    (.initial a ha) (hE (hchoice a ha)) hE
  obtain ⟨x, y, hxy, hx, hy⟩ := (mem_duplicate A a _).mp (hdup a ha)
  have hne : (preimage A a V).Nonempty :=
    ⟨x, (mem_preimage A a V x).mpr (hx.symm ▸ hd)⟩
  have hclosed : Closed G (preimage A a V) := by
    intro s hs t hst
    apply (mem_preimage A a V t).mpr
    exact terminal_candidate hchoice hterm hV.1 ha (.image hst a ha)
      ((mem_preimage A a V s).mp hs) hE
  exact minimumSink_of_nonempty_closed_card_le hV hne hclosed
    (card_preimage_le_of_excluded_subset hE)

/-- Equation (6): permutation preimages preserve the family of minimum sinks.
On a finite state set, having no excluded state is equivalent to being a permutation. -/
def PermutationSinkClosure (A : Automaton Q Alphabet) (G : Graph Q) : Prop :=
  ∀ a, excluded A a = ∅ → ∀ V, MinimumSink G V → MinimumSink G (preimage A a V)

theorem terminal_preimage {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Graph Q} (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hterm : Terminal A pick dup G) (hperm : PermutationSinkClosure A G)
    {V : Finset Q} (hV : MinimumSink G V) {a : Alphabet} (hE : excluded A a ⊆ V) :
    MinimumSink G (preimage A a V) := by
  classical
  by_cases ha : (excluded A a).Nonempty
  · exact terminal_singular_preimage hchoice hdup hterm hV ha hE
  · exact hperm a (Finset.not_nonempty_iff_eq_empty.mp ha) V hV

theorem minimumSink_compl_unreachable {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {G : Graph Q}
    (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hterm : Terminal A pick dup G) (hperm : PermutationSinkClosure A G)
    {V : Finset Q} (hV : MinimumSink G V) : ¬ Reachable A Vᶜ :=
  minimumSink_compl_unreachable_of_preimage_closed
    (fun _ _ hC hE => terminal_preimage hchoice hdup hterm hperm hC hE) hV

theorem minimumSink_compl_maxUnreachable {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {G : Graph Q}
    (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hsafe : GraphSound A G) (hterm : Terminal A pick dup G)
    (hperm : PermutationSinkClosure A G) {V : Finset Q}
    (hV : MinimumSink G V) (hproper : V ≠ Finset.univ) : MaxUnreachable A Vᶜ := by
  let : Nonempty Q := ⟨hV.1.1.choose⟩
  exact ((correct_of_minimumSink_compl_unreachable hsafe
    (fun _ hC => minimumSink_compl_unreachable hchoice hdup hterm hperm hC)).2 Vᶜ).mpr
    ⟨compl_nonempty_of_ne_univ hproper, by simpa only [compl_compl] using hV⟩

/-- Theorem 5.3, including the complete family of maximal witnesses. -/
theorem terminal_correct [Nonempty Q] {A : Automaton Q Alphabet}
    {pick dup : Alphabet → Q} {G : Graph Q}
    (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hsafe : GraphSound A G) (hterm : Terminal A pick dup G)
    (hperm : PermutationSinkClosure A G) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path G x y) ∧
    (∀ W : Finset Q, MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) :=
  correct_of_minimumSink_compl_unreachable hsafe
    (fun _ hV => minimumSink_compl_unreachable hchoice hdup hterm hperm hV)

theorem bijective_of_excluded_empty {A : Automaton Q Alphabet} {a : Alphabet}
    (ha : excluded A a = ∅) : Function.Bijective (A.step a) := by
  have hsurj : Function.Surjective (A.step a) := by
    intro q
    have hq : q ∈ image A a Finset.univ := by
      by_contra hn
      have he := (mem_excluded A a q).mpr hn
      exact Finset.notMem_empty q (ha ▸ he)
    obtain ⟨x, _, hx⟩ := (mem_image A a Finset.univ q).mp hq
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- A permutation preserving edges also preserves minimum sinks by preimage. -/
theorem minimumSink_preimage_permutation {A : Automaton Q Alphabet} {G : Graph Q}
    {a : Alphabet} (ha : excluded A a = ∅)
    (hmap : ∀ x y, G x y → G (A.step a x) (A.step a y))
    {V : Finset Q} (hV : MinimumSink G V) : MinimumSink G (preimage A a V) := by
  have hclosed : Closed G (preimage A a V) := by
    intro x hx y hxy
    exact (mem_preimage A a V y).mpr
      (hV.1.2.1 _ ((mem_preimage A a V x).mp hx) _ (hmap x y hxy))
  have havoid : Disjoint (excluded A a) V := by rw [ha]; exact Finset.disjoint_empty_left V
  have himage := image_preimage_of_disjoint havoid
  exact minimumSink_of_nonempty_closed_card_le hV
    (Finset.image_nonempty.mp (himage.symm ▸ hV.1.1)) hclosed
    (card_preimage_le_of_excluded_subset (ha ▸ Finset.empty_subset V))

omit [Fintype Q] [DecidableEq Q] in
/-- The graph invariant in Section 5 transfers minimum-sink membership. -/
theorem minimumSink_iff_of_same_sinks {G H : Graph Q}
    (hsinks : ∀ C, Sink G C ↔ Sink H C) {V : Finset Q} :
    MinimumSink G V ↔ MinimumSink H V := by
  constructor
  · rintro ⟨hV, hmin⟩
    exact ⟨(hsinks V).mp hV, fun C hC => hmin C ((hsinks C).mpr hC)⟩
  · rintro ⟨hV, hmin⟩
    exact ⟨(hsinks V).mpr hV, fun C hC => hmin C ((hsinks C).mp hC)⟩

/-- The permutation condition required by `terminal_correct` follows from the
stated invariant with the proof graph `H`; it need not hold edgewise in sparse `G`. -/
theorem permutationSinkClosure_of_same_sinks {A : Automaton Q Alphabet}
    {G H : Graph Q} (hsinks : ∀ C, Sink G C ↔ Sink H C)
    (hmap : ∀ a, excluded A a = ∅ → ∀ x y, H x y → H (A.step a x) (A.step a y)) :
    PermutationSinkClosure A G := by
  intro a ha V hV
  apply (minimumSink_iff_of_same_sinks hsinks).mpr
  exact minimumSink_preimage_permutation ha (hmap a ha)
    ((minimumSink_iff_of_same_sinks hsinks).mp hV)

/-- A word containing only permutation letters. -/
def PermutationWord (A : Automaton Q Alphabet) (w : List Alphabet) : Prop :=
  ∀ a ∈ w, excluded A a = ∅

def stateWord (A : Automaton Q Alphabet) (q : Q) (w : List Alphabet) : Q :=
  w.foldl (fun x a => A.step a x) q

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stateWord_nil (A : Automaton Q Alphabet) (q : Q) :
    stateWord A q [] = q := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stateWord_cons (A : Automaton Q Alphabet) (q : Q)
    (a : Alphabet) (w : List Alphabet) :
    stateWord A q (a :: w) = stateWord A (A.step a q) w := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem stateWord_append (A : Automaton Q Alphabet) (q : Q) (w v : List Alphabet) :
    stateWord A q (w ++ v) = stateWord A (stateWord A q w) v :=
  List.foldl_append

/-- One structural induction supplies bijectivity for every permutation word. -/
theorem stateWord_bijective {A : Automaton Q Alphabet} {w : List Alphabet}
    (hw : PermutationWord A w) : Function.Bijective (fun q => stateWord A q w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons a w ih =>
      exact (ih (fun b hb => hw b (List.mem_cons_of_mem a hb))).comp
        (bijective_of_excluded_empty (hw a List.mem_cons_self))

/-- The word formulation of the permutation orbit used in Lemma 5.1. -/
def PermutationOrbit (A : Automaton Q Alphabet) (e q : Q) : Prop :=
  ∃ w, PermutationWord A w ∧ stateWord A e w = q

theorem evalWord_erase_of_permutationWord {A : Automaton Q Alphabet}
    {w : List Alphabet} (hw : PermutationWord A w) (q : Q) :
    evalWord A (Finset.univ.erase q) w = Finset.univ.erase (stateWord A q w) := by
  have hb := stateWord_bijective hw
  rw [evalWord_image]
  change (Finset.univ.erase q).image (fun p => stateWord A p w) = _
  rw [Finset.image_erase hb.1, Finset.image_univ_of_surjective hb.2]

theorem image_erase_of_permutation {A : Automaton Q Alphabet} {a : Alphabet}
    (ha : excluded A a = ∅) (q : Q) :
    image A a (Finset.univ.erase q) = Finset.univ.erase (A.step a q) :=
  evalWord_erase_of_permutationWord (w := [a]) (by simpa [PermutationWord] using ha) q

theorem predecessor_eq_preimage_of_injective {A : Automaton Q Alphabet}
    {a : Alphabet} (ha : Function.Injective (A.step a)) {S T : Finset Q}
    (h : image A a T = S) : T = preimage A a S := by
  apply Finset.ext
  intro q
  constructor
  · intro hq
    apply (mem_preimage A a S q).mpr
    rw [← h]
    exact (mem_image A a T _).mpr ⟨q, hq, rfl⟩
  · intro hq
    have hq' := (mem_preimage A a S q).mp hq
    rw [← h] at hq'
    obtain ⟨x, hx, hxeq⟩ := (mem_image A a T _).mp hq'
    exact ha hxeq ▸ hx

theorem preimage_erase_of_permutation {A : Automaton Q Alphabet} {a : Alphabet}
    (ha : excluded A a = ∅) (q : Q) :
    preimage A a (Finset.univ.erase (A.step a q)) = Finset.univ.erase q := by
  have hb := (bijective_of_excluded_empty ha).1
  apply Finset.ext
  intro t
  simp only [mem_preimage, Finset.mem_erase, Finset.mem_univ, and_true]
  exact not_congr hb.eq_iff

theorem excluded_eq_singleton_of_image_erase {A : Automaton Q Alphabet}
    {a : Alphabet} {S : Finset Q} {q : Q}
    (hS : image A a S = Finset.univ.erase q)
    (ha : (excluded A a).Nonempty) : excluded A a = {q} := by
  have hsub : excluded A a ⊆ {q} := by
    intro e he
    apply Finset.mem_singleton.mpr
    by_contra hne
    have heS : e ∈ image A a S := hS.symm ▸
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e⟩
    obtain ⟨x, _, hx⟩ := (mem_image A a S e).mp heS
    exact (mem_excluded A a e).mp he
      ((mem_image A a Finset.univ e).mpr ⟨x, Finset.mem_univ x, hx⟩)
  obtain ⟨e, he⟩ := ha
  have heq : e = q := Finset.mem_singleton.mp (hsub he)
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (heq ▸ he))

theorem image_univ_of_excluded_singleton {A : Automaton Q Alphabet}
    {a : Alphabet} {q : Q} (ha : excluded A a = {q}) :
    image A a Finset.univ = Finset.univ.erase q := by
  apply Finset.ext
  intro t
  have hiff : t ∉ image A a Finset.univ ↔ t = q := by
    rw [← mem_excluded, ha, Finset.mem_singleton]
  simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using not_congr hiff

/-- Lemma 5.1: an `(n-1)`-set is reachable exactly when the missing state is
in the permutation orbit of the unique excluded state of some rank-`(n-1)` letter. -/
theorem orbit_criterion (A : Automaton Q Alphabet) (q : Q) :
    Reachable A (Finset.univ.erase q) ↔
      ∃ a e, excluded A a = {e} ∧ PermutationOrbit A e q := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    induction w using List.reverseRecOn generalizing q with
    | nil =>
        have hq : q ∈ evalWord A Finset.univ [] := Finset.mem_univ q
        rw [hw] at hq
        exact ((Finset.mem_erase.mp hq).1 rfl).elim
    | append_singleton w a ih =>
        have himage : image A a (evalWord A Finset.univ w) = Finset.univ.erase q := by
          simpa only [evalWord_append, evalWord_cons, evalWord_nil] using hw
        by_cases ha : (excluded A a).Nonempty
        · exact ⟨a, q, excluded_eq_singleton_of_image_erase himage ha,
            [], (fun b hb => (List.not_mem_nil hb).elim), rfl⟩
        · have hae := Finset.not_nonempty_iff_eq_empty.mp ha
          have hb := bijective_of_excluded_empty hae
          obtain ⟨p, hp⟩ := hb.2 q
          have hpre := predecessor_eq_preimage_of_injective hb.1 himage
          rw [← hp, preimage_erase_of_permutation hae] at hpre
          obtain ⟨b, e, he, v, hv, hev⟩ := ih p hpre
          refine ⟨b, e, he, v ++ [a], ?_, ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact hv c hc
            · have hca : c = a := List.mem_singleton.mp hc
              exact hca.symm ▸ hae
          · simpa only [stateWord_append, hev, stateWord_cons, stateWord_nil] using hp
  · rintro ⟨a, e, ha, w, hw, heq⟩
    refine ⟨a :: w, ?_⟩
    rw [evalWord_cons, image_univ_of_excluded_singleton ha,
      evalWord_erase_of_permutationWord hw, heq]

theorem maxUnreachable_erase_of_unreachable {A : Automaton Q Alphabet}
    (hn : 2 ≤ Fintype.card Q) {q : Q}
    (hq : ¬ Reachable A (Finset.univ.erase q)) :
    MaxUnreachable A (Finset.univ.erase q) := by
  have hc : (Finset.univ.erase q).card = Fintype.card Q - 1 := by
    simpa only [Finset.card_univ] using Finset.card_erase_of_mem (Finset.mem_univ q)
  have hne : (Finset.univ.erase q).Nonempty := by
    apply Finset.card_pos.mp
    omega
  refine ⟨hne, hq, ?_⟩
  intro S _ hS
  have hlt : S.card < Fintype.card Q := by
    by_contra hnot
    have heq : S = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ S) (by simpa only [Finset.card_univ] using Nat.le_of_not_gt hnot)
    exact hS (heq.symm ▸ reachable_univ A)
  omega

/-- On failure of the orbit test, its failing singleton complements represent
exactly all maximum-cardinality unreachable sets, as claimed after Lemma 5.1. -/
theorem orbit_failure_certificates {A : Automaton Q Alphabet}
    (hn : 2 ≤ Fintype.card Q)
    (hfail : ∃ q, ¬ ∃ a e, excluded A a = {e} ∧ PermutationOrbit A e q)
    (W : Finset Q) :
    MaxUnreachable A W ↔ ∃ q, W = Finset.univ.erase q ∧
      ¬ ∃ a e, excluded A a = {e} ∧ PermutationOrbit A e q := by
  obtain ⟨q₀, hq₀⟩ := hfail
  have hbase := maxUnreachable_erase_of_unreachable hn
    (fun h => hq₀ ((orbit_criterion A q₀).mp h))
  constructor
  · intro hW
    have hcard : W.card = Fintype.card Q - 1 := by
      rw [hW.card_eq hbase, Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ]
    have hc : Wᶜ.card = 1 := by
      have hsum := Finset.card_add_card_compl W
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
    have heq : W = Finset.univ.erase q := by
      have heq' := congrArg (fun S : Finset Q => Sᶜ) hq
      simp only [compl_compl] at heq'
      rw [heq']
      ext x
      simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
    refine ⟨q, heq, ?_⟩
    intro h
    exact hW.not_reachable (heq.symm ▸ (orbit_criterion A q).mpr h)
  · rintro ⟨q, rfl, hq⟩
    exact maxUnreachable_erase_of_unreachable hn
      (fun h => hq ((orbit_criterion A q).mp h))

/-- The safe-edge argument extends to every word over the permutation letters. -/
theorem safe_permutationWord_image {A : Automaton Q Alphabet} {w : List Alphabet}
    (hw : PermutationWord A w) {s t : Q} (hst : EdgeSound A s t) :
    EdgeSound A (stateWord A s w) (stateWord A t w) := by
  intro W hW
  exact hst.image_of_preserves_reachable (f := fun q => stateWord A q w)
    (fun S hS => by simpa only [stateWord, evalWord_image] using reachable_evalWord hS w)
    hW (by
      rw [Finset.image_univ_of_surjective (stateWord_bijective hw).2]
      exact Finset.subset_univ W)

/-- Safe implications remain safe under every permutation letter. -/
theorem safe_permutation_image {A : Automaton Q Alphabet} {a : Alphabet}
    (ha : excluded A a = ∅) {s t : Q} (hst : EdgeSound A s t) :
    EdgeSound A (A.step a s) (A.step a t) :=
  safe_permutationWord_image (w := [a]) (by simpa [PermutationWord] using ha) hst

theorem graphSound_of_paths {A : Automaton Q Alphabet} {G H : Graph Q}
    (hH : GraphSound A H) (hpaths : ∀ x y, G x y → Path H x y) : GraphSound A G := by
  intro x y hxy
  exact hH.path (hpaths x y hxy)

/-- The terminal correctness theorem with the proof graph `H` and the
invariant used by component maintenance supplied explicitly. -/
theorem terminal_correct_of_graph_invariant [Nonempty Q]
    {A : Automaton Q Alphabet} {pick dup : Alphabet → Q} {G H : Graph Q}
    (hchoice : ValidChoice A pick) (hdup : ValidDuplicateChoice A dup)
    (hterm : Terminal A pick dup G) (hH : GraphSound A H)
    (hpaths : ∀ x y, G x y → Path H x y)
    (hsinks : ∀ C, Sink G C ↔ Sink H C)
    (hmap : ∀ a, excluded A a = ∅ → ∀ x y, H x y → H (A.step a x) (A.step a y)) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path G x y) ∧
    (∀ W : Finset Q, MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) :=
  terminal_correct hchoice hdup (graphSound_of_paths hH hpaths) hterm
    (permutationSinkClosure_of_same_sinks hsinks hmap)

end DraftV30
end CompleteReachability
