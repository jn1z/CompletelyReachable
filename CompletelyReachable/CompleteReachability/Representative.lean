import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Parent-path compression and its operation count

`Walk` records the successive recursive calls of Representative, including its
last call at a root. The returned parent map redirects exactly these states
to that root. The potential counts parent links whose target is not a root.
-/

namespace CompleteReachability.Representative

universe u
variable {Q : Type u}

def Ranked (p : Q → Q) (rank : Q → ℕ) : Prop :=
  ∀ q, p q ≠ q → rank (p q) < rank q

def Forest (p : Q → Q) : Prop := ∃ rank : Q → ℕ, Ranked p rank

inductive Walk (p : Q → Q) : Q → List Q → Q → Prop
  | root {q} (hq : p q = q) : Walk p q [q] q
  | step {q xs r} (hq : p q ≠ q) (tail : Walk p (p q) xs r) :
      Walk p q (q :: xs) r

theorem Walk.start_mem {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : q ∈ xs := by
  cases h <;> simp

theorem Walk.root_mem {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : r ∈ xs := by
  induction h with
  | root => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Walk.root_fixed {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : p r = r := by
  induction h with
  | root hr => exact hr
  | step _ _ ih => exact ih

theorem Walk.of_start_fixed {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) (hq : p q = q) : xs = [q] ∧ r = q := by
  cases h with
  | root => exact ⟨rfl, rfl⟩
  | step hn _ => exact False.elim (hn hq)

theorem Walk.only_root_fixed {p : Q → Q} {q r v : Q} {xs : List Q}
    (h : Walk p q xs r) (hv : v ∈ xs) (hfixed : p v = v) : v = r := by
  induction h with
  | root =>
      have heq := List.mem_singleton.mp hv
      rw [heq]
  | step hq _ ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact False.elim (hq hfixed)
      · exact ih hv

theorem Walk.rank_le {p : Q → Q} {rank : Q → ℕ} (hRank : Ranked p rank)
    {q r v : Q} {xs : List Q} (h : Walk p q xs r) (hv : v ∈ xs) :
    rank v ≤ rank q := by
  induction h with
  | root =>
      have heq := List.mem_singleton.mp hv
      rw [heq]
  | @step q xs r hq htail ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_rfl
      · exact (ih hv).trans (hRank q hq).le

theorem Walk.root_rank_lt {p : Q → Q} {rank : Q → ℕ} (hRank : Ranked p rank)
    {q r v : Q} {xs : List Q} (h : Walk p q xs r) (hv : v ∈ xs) (hne : r ≠ v) :
    rank r < rank v := by
  induction h with
  | root => simp only [List.mem_singleton] at hv; exact False.elim (hne hv.symm)
  | @step q xs r hq htail ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (htail.rank_le hRank htail.root_mem).trans_lt (hRank _ hq)
      · exact ih hv hne

/-- A completed parent walk cannot revisit a state: determinism would make
the remaining walk both a suffix and the entire walk. This needs no global
forest hypothesis, which is used separately to guarantee existence. -/
theorem Walk.nodup {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : xs.Nodup := by
  have length_le {q r v s : Q} {xs ys : List Q}
      (h : Walk p q xs r) (hv : v ∈ xs) (other : Walk p v ys s) :
      ys.length ≤ xs.length := by
    induction h generalizing v ys s with
    | root hq =>
        have heq := List.mem_singleton.mp hv
        subst v
        rw [(other.of_start_fixed hq).1]
    | @step q xs r hq tail ih =>
        rcases List.mem_cons.mp hv with rfl | hv
        · cases other with
          | root hfixed => exact False.elim (hq hfixed)
          | step _ next => exact Nat.add_le_add_right (ih tail.start_mem next) 1
        · exact (ih hv other).trans (Nat.le_succ _)
  induction h with
  | root => simp
  | @step q xs r hq htail ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      have hle := length_le htail hmem (Walk.step hq htail)
      simp only [List.length_cons] at hle
      omega

theorem exists_walk (p : Q → Q) (rank : Q → ℕ) (hRank : Ranked p rank) (q : Q) :
    ∃ xs r, Walk p q xs r := by
  by_cases hq : p q = q
  · exact ⟨[q], q, .root hq⟩
  · obtain ⟨xs, r, hw⟩ := exists_walk p rank hRank (p q)
    exact ⟨q :: xs, r, .step hq hw⟩
termination_by rank q
decreasing_by exact hRank q hq

variable [DecidableEq Q]

def compress (p : Q → Q) (xs : List Q) (r : Q) : Q → Q :=
  fun q => if q ∈ xs then r else p q

theorem compress_cons (p : Q → Q) (q : Q) (xs : List Q) (r : Q) :
    compress p (q :: xs) r = Function.update (compress p xs r) q r := by
  funext v
  by_cases hv : v = q <;> simp [compress, hv]

theorem compress_fixed_singleton {p : Q → Q} {q : Q} (hq : p q = q) :
    compress p [q] q = p := by
  funext v
  by_cases hv : v = q
  · subst v; simp [compress, hq]
  · simp [compress, hv]

theorem compress_fixed {p : Q → Q} {q r : Q} {xs : List Q} (h : Walk p q xs r) :
    compress p xs r r = r := by simp [compress, h.root_mem]

/-- Compressing a completed parent walk leaves precisely the same roots.
No global forest hypothesis is needed for this conditional statement. -/
theorem compress_fixed_iff {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) (v : Q) : compress p xs r v = v ↔ p v = v := by
  by_cases hv : v ∈ xs
  · simp only [compress, ite_eq_left hv]
    exact ⟨fun hrv => hrv ▸ h.root_fixed, fun hpv => (h.only_root_fixed hv hpv).symm⟩
  · simp only [compress, ite_eq_right hv]

theorem compress_ranked {p : Q → Q} {rank : Q → ℕ} (hRank : Ranked p rank)
    {q r : Q} {xs : List Q} (h : Walk p q xs r) :
    Ranked (compress p xs r) rank := by
  intro v hne
  by_cases hv : v ∈ xs
  · simp only [compress, ite_eq_left hv] at hne ⊢
    exact h.root_rank_lt hRank hv hne
  · simp only [compress, ite_eq_right hv] at hne ⊢
    exact hRank v hne

/-- This is the literal recursive read, recursive call, and write-back rule. -/
inductive Find : (Q → Q) → Q → (Q → Q) → Q → ℕ → Prop
  | root {p q} (hq : p q = q) : Find p q p q 1
  | step {p p' q r cost} (hq : p q ≠ q) (tail : Find p (p q) p' r cost) :
      Find p q (Function.update p' q r) r (cost + 1)

theorem Walk.find {p : Q → Q} {q r : Q} {xs : List Q} (h : Walk p q xs r) :
    Find p q (compress p xs r) r xs.length := by
  induction h with
  | @root q hq =>
      simpa only [compress_fixed_singleton hq, List.length_singleton] using (Find.root hq)
  | @step q xs r hq htail ih =>
      simpa only [compress_cons, List.length_cons] using (Find.step hq ih)

theorem Find.walk {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) :
    ∃ xs, Walk p q xs r ∧ p' = compress p xs r ∧ cost = xs.length := by
  induction h with
  | @root q hq =>
      exact ⟨[q], .root hq, (compress_fixed_singleton hq).symm, rfl⟩
  | @step p' q r cost hq htail ih =>
      obtain ⟨xs, hx, rfl, rfl⟩ := ih
      exact ⟨q :: xs, .step hq hx, (compress_cons ..).symm, rfl⟩

/-- A completed query preserves precisely the original parent roots. -/
theorem Find.fixed_iff {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) (v : Q) : p' v = v ↔ p v = v := by
  obtain ⟨xs, hw, rfl, _⟩ := h.walk
  exact compress_fixed_iff hw v

theorem find_exists {p : Q → Q} (hForest : Forest p) (q : Q) :
    ∃ p' r cost, Find p q p' r cost := by
  obtain ⟨rank, hRank⟩ := hForest
  obtain ⟨xs, r, hwalk⟩ := exists_walk p rank hRank q
  exact ⟨compress p xs r, r, xs.length, hwalk.find⟩

theorem Find.forest {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) (hForest : Forest p) : Forest p' := by
  obtain ⟨rank, hRank⟩ := hForest
  obtain ⟨xs, hw, rfl, _⟩ := h.walk
  exact ⟨rank, compress_ranked hRank hw⟩

variable [Fintype Q]

def badLinks (p : Q → Q) : Finset Q := Finset.univ.filter (fun q => p (p q) ≠ p q)

@[simp] theorem mem_badLinks {p : Q → Q} {q : Q} : q ∈ badLinks p ↔ p (p q) ≠ p q := by
  simp [badLinks]

/-- Exactly the visited bad links disappear: outside the walk parent
entries are unchanged, and compression preserves every root status. -/
theorem compress_badLinks_eq {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : badLinks (compress p xs r) = badLinks p \ xs.toFinset := by
  ext v
  by_cases hv : v ∈ xs
  · simp [mem_badLinks, compress, hv, h.root_mem]
  · simp only [mem_badLinks, Finset.mem_sdiff, List.mem_toFinset, hv, not_false_eq_true, and_true]
    rw [show compress p xs r v = p v by simp [compress, hv]]
    exact not_congr (compress_fixed_iff h (p v))

theorem compress_badLinks_subset {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : badLinks (compress p xs r) ⊆ badLinks p \ xs.toFinset :=
  (compress_badLinks_eq h).subset

omit [Fintype Q] in
/-- A completed walk consists of its bad links, followed by the last
nonroot and the root (or just the root when it starts there). -/
theorem Walk.length_eq_bad_add {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) :
    xs.length = (xs.filter (fun v => p (p v) ≠ p v)).length +
      if p q = q then 1 else 2 := by
  induction h with
  | root hq => simp [hq]
  | @step q xs r hq htail ih =>
      by_cases hp : p (p q) = p q
      · obtain ⟨rfl, rfl⟩ := htail.of_start_fixed hp
        simp [hp, hq]
      · have hb : decide (p (p q) ≠ p q) = true := by simp [hp]
        simp only [List.length_cons, List.filter_cons, hb, ite_true, ite_eq_right hq, ite_eq_right hp] at ih ⊢
        simp only [ih, Nat.add_left_comm, Nat.add_comm]

omit [Fintype Q] in
theorem Walk.length_le_bad_add_two {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) :
    xs.length ≤ (xs.filter (fun v => p (p v) ≠ p v)).length + 2 := by
  rw [h.length_eq_bad_add]
  exact Nat.add_le_add_left (by split <;> decide) _

/-- Exact accounting: each removed bad link pays for one recursive call;
the remaining cost is one call at a root and two calls otherwise. -/
theorem Find.amortized_eq {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) :
    cost + (badLinks p').card = (if p q = q then 1 else 2) + (badLinks p).card := by
  obtain ⟨xs, hw, rfl, rfl⟩ := h.walk
  have hfilter : (xs.filter (fun v => p (p v) ≠ p v)).length =
      (badLinks p ∩ xs.toFinset).card := by
    rw [← List.toFinset_card_of_nodup
      (hw.nodup.filter (fun v => decide (p (p v) ≠ p v)))]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_inter, mem_badLinks,
      decide_eq_true_eq]
    exact and_comm
  rw [compress_badLinks_eq hw, hw.length_eq_bad_add, hfilter]
  calc
    _ = (if p q = q then 1 else 2) +
        ((badLinks p \ xs.toFinset).card + (badLinks p ∩ xs.toFinset).card) := by ac_rfl
    _ = _ := by rw [Finset.card_sdiff_add_card_inter]

theorem Find.amortized {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) :
    cost + (badLinks p').card ≤ 2 + (badLinks p).card := by
  rw [h.amortized_eq]
  exact Nat.add_le_add_right (by split <;> decide) _

omit [Fintype Q] [DecidableEq Q] in
theorem Walk.mem_of_closed {p : Q → Q} {q r : Q} {xs : List Q}
    (h : Walk p q xs r) : ∀ {C : Finset Q}, q ∈ C →
    (∀ x ∈ C, p x ∈ C) → ∀ v ∈ xs, v ∈ C := by
  induction h with
  | root =>
      intro C hq _ v hv
      have heq := List.mem_singleton.mp hv
      exact heq ▸ hq
  | @step q xs r hn ht ih =>
      intro C hq hclosed v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hq
      · exact ih (hclosed q hq) hclosed v hv

omit [Fintype Q] in
theorem Find.cost_le_closed_card {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) {C : Finset Q}
    (hq : q ∈ C) (hclosed : ∀ x ∈ C, p x ∈ C) : cost ≤ C.card := by
  obtain ⟨xs, hw, _, rfl⟩ := h.walk
  have hsub : xs.toFinset ⊆ C := by
    intro v hv
    exact hw.mem_of_closed hq hclosed v (List.mem_toFinset.mp hv)
  rw [← List.toFinset_card_of_nodup hw.nodup]
  exact Finset.card_le_card hsub

inductive Queries : (Q → Q) → List Q → (Q → Q) → ℕ → Prop
  | nil (p) : Queries p [] p 0
  | cons {p p' p'' q qs r c d} (first : Find p q p' r c)
      (rest : Queries p' qs p'' d) : Queries p (q :: qs) p'' (c + d)

omit [Fintype Q] in
theorem Queries.forest {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) (hF : Forest p) : Forest p' := by
  induction h with
  | nil => exact hF
  | cons hf _ ih => exact ih (hf.forest hF)

omit [Fintype Q] in
theorem queries_exist {p : Q → Q} (hF : Forest p) (qs : List Q) :
    ∃ p' cost, Queries p qs p' cost := by
  induction qs generalizing p with
  | nil => exact ⟨p, 0, .nil p⟩
  | cons q qs ih =>
      obtain ⟨p', r, c, hf⟩ := find_exists hF q
      obtain ⟨p'', d, hq⟩ := ih (hf.forest hF)
      exact ⟨p'', c + d, .cons hf hq⟩

/-- Exact telescoping over any completed query list. Root status is
preserved, so every query contributes one base call and one more exactly
when its queried state was initially a nonroot. Repetitions are allowed. -/
theorem Queries.amortized_eq {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) :
    cost + (badLinks p').card = qs.length +
      (qs.filter (fun q => p q ≠ q)).length + (badLinks p).card := by
  induction h with
  | nil => simp
  | @cons p p' p'' q qs r c d hf hr ih =>
      have hfirst := hf.amortized_eq
      have hfilter : qs.filter (fun q => p' q ≠ q) = qs.filter (fun q => p q ≠ q) := by
        apply List.filter_congr
        intro v _
        exact decide_eq_decide.mpr (not_congr (hf.fixed_iff v))
      rw [hfilter] at ih
      calc
        c + d + (badLinks p'').card = c + (d + (badLinks p'').card) := Nat.add_assoc ..
        _ = c + (qs.length + (qs.filter (fun q => p q ≠ q)).length + (badLinks p').card) := by rw [ih]
        _ = qs.length + (qs.filter (fun q => p q ≠ q)).length + (c + (badLinks p').card) := by ac_rfl
        _ = qs.length + (qs.filter (fun q => p q ≠ q)).length +
            ((if p q = q then 1 else 2) + (badLinks p).card) := by rw [hfirst]
        _ = _ := by
          by_cases hq : p q = q <;> simp [hq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          exact Nat.add_assoc 1 1 _

theorem Queries.amortized {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) :
    cost + (badLinks p').card ≤ 2 * qs.length + (badLinks p).card := by
  rw [h.amortized_eq, Nat.two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left (List.length_filter_le _ _) _) _

/-- In particular a complete sweep of n states costs at most 3n recursive calls. -/
theorem Queries.cost_le {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) :
    cost ≤ 2 * qs.length + Fintype.card Q := by
  exact (Nat.le_add_right cost _).trans <|
    h.amortized.trans (Nat.add_le_add_left (Finset.card_le_univ _) _)

theorem Find.bad_subset {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) : badLinks p' ⊆ badLinks p := by
  obtain ⟨xs, hw, rfl, _⟩ := h.walk
  exact (compress_badLinks_subset hw).trans Finset.sdiff_subset

theorem Find.start_not_bad {p p' : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) : q ∉ badLinks p' := by
  obtain ⟨xs, hw, rfl, _⟩ := h.walk
  rw [compress_badLinks_eq hw]
  simp [hw.start_mem]

theorem Queries.bad_subset {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) : badLinks p' ⊆ badLinks p \ qs.toFinset := by
  induction h with
  | nil => simp
  | @cons p p' p'' q qs r c d hf hr ih =>
      intro v hv
      have hrest := Finset.mem_sdiff.mp (ih hv)
      refine Finset.mem_sdiff.mpr ⟨hf.bad_subset hrest.1, ?_⟩
      intro hmem
      rcases List.mem_cons.mp (List.mem_toFinset.mp hmem) with rfl | hmem
      · exact hf.start_not_bad hrest.1
      · exact hrest.2 (List.mem_toFinset.mpr hmem)

theorem Queries.full_sweep {p p' : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) (hqs : qs.toFinset = Finset.univ) :
    ∀ q, p' (p' q) = p' q := by
  intro q
  by_contra hne
  have hnot := (Finset.mem_sdiff.mp (h.bad_subset (mem_badLinks.mpr hne))).2
  rw [hqs] at hnot
  exact hnot (Finset.mem_univ q)

omit [Fintype Q] [DecidableEq Q] in
/-- The root labels agree along parent edges and identify precisely the roots. -/
def RootMap (p rho : Q → Q) : Prop :=
  ∀ q, p (rho q) = rho q ∧ rho (p q) = rho q ∧ (p q = q → rho q = q)

omit [Fintype Q] [DecidableEq Q] in
theorem RootMap.idempotent {p rho : Q → Q} (h : RootMap p rho) (q : Q) :
    rho (rho q) = rho q := (h (rho q)).2.2 (h q).1

omit [Fintype Q] [DecidableEq Q] in
theorem Walk.root_label {p rho : Q → Q} (hR : RootMap p rho)
    {q r : Q} {xs : List Q} (h : Walk p q xs r) : rho q = r := by
  induction h with
  | root hq => exact (hR _).2.2 hq
  | step _ _ ih => exact ((hR _).2.1).symm.trans ih

omit [Fintype Q] [DecidableEq Q] in
theorem Walk.member_label {p rho : Q → Q} (hR : RootMap p rho)
    {q r v : Q} {xs : List Q} (h : Walk p q xs r) (hv : v ∈ xs) : rho v = r := by
  induction h with
  | root hq =>
      have heq := List.mem_singleton.mp hv
      rw [heq]
      exact (hR _).2.2 hq
  | @step q xs r hq ht ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (Walk.step hq ht).root_label hR
      · exact ih hv

omit [Fintype Q] in
theorem Find.rootMap {p p' rho : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) (hR : RootMap p rho) : RootMap p' rho := by
  obtain ⟨xs, hw, rfl, _⟩ := h.walk
  intro v
  refine ⟨(h.fixed_iff _).mpr (hR v).1, ?_, ?_⟩
  · by_cases hv : v ∈ xs
    · have hl := hw.member_label hR hv
      have hr := (hR r).2.2 hw.root_fixed
      simp only [compress, ite_eq_left hv, hr, hl]
    · simp only [compress, ite_eq_right hv, (hR v).2.1]
  · exact fun hfixed => (hR v).2.2 ((h.fixed_iff _).mp hfixed)

omit [Fintype Q] in
theorem Find.result {p p' rho : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) (hR : RootMap p rho) : r = rho q := by
  obtain ⟨xs, hw, _, _⟩ := h.walk
  exact (hw.root_label hR).symm

theorem Find.class_cost {p p' rho : Q → Q} {q r : Q} {cost : ℕ}
    (h : Find p q p' r cost) (hR : RootMap p rho) :
    cost ≤ (Finset.univ.filter (fun v => rho v = rho q)).card := by
  apply h.cost_le_closed_card
  · simp
  · intro v hv
    have heq := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hR v).2.1).trans heq⟩

omit [Fintype Q] in
theorem Queries.rootMap {p p' rho : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) (hR : RootMap p rho) : RootMap p' rho := by
  induction h with
  | nil => exact hR
  | cons hf _ ih => exact ih (hf.rootMap hR)

theorem Queries.sweep_roots {p p' rho : Q → Q} {qs : List Q} {cost : ℕ}
    (h : Queries p qs p' cost) (hR : RootMap p rho)
    (hqs : qs.toFinset = Finset.univ) : p' = rho := by
  funext q
  have hr := h.rootMap hR
  have hf := h.full_sweep hqs q
  exact ((hr (p' q)).2.2 hf).symm.trans (hr q).2.1

omit [Fintype Q] in
def contract (p : Q → Q) (C : Finset Q) (u : Q) : Q → Q :=
  fun q => if q ∈ C then u else p q

omit [Fintype Q] in
def contractedRoots (rho : Q → Q) (C : Finset Q) (u : Q) : Q → Q :=
  fun q => if rho q ∈ C then u else rho q

omit [Fintype Q] in
theorem contract_rootMap {p rho : Q → Q} (hR : RootMap p rho)
    (C : Finset Q) (u : Q) (hu : u ∈ C) (hC : ∀ v ∈ C, p v = v) :
    RootMap (contract p C u) (contractedRoots rho C u) := by
  have huR : rho u = u := (hR u).2.2 (hC u hu)
  intro q
  refine ⟨?_, ?_, ?_⟩
  · by_cases hq : rho q ∈ C
    · simp [contractedRoots, hq, contract, hu]
    · simp [contractedRoots, hq, contract, (hR q).1]
  · by_cases hq : q ∈ C
    · have hqr : rho q = q := (hR q).2.2 (hC q hq)
      simp [contract, hq, contractedRoots, huR, hu, hqr]
    · simp only [contract, ite_eq_right hq, contractedRoots, (hR q).2.1]
  · intro hfixed
    by_cases hq : q ∈ C
    · have hqr : rho q = q := (hR q).2.2 (hC q hq)
      simpa only [contract, ite_eq_left hq, contractedRoots, hqr] using hfixed
    · have hpq : p q = q := by simpa [contract, hq] using hfixed
      have hrq := (hR q).2.2 hpq
      simp [contractedRoots, hrq, hq]

omit [Fintype Q] in
/-- Reassigning old roots to old roots that are fixed by the new parent map
preserves a forest. Nonroot links stay unchanged; no finite state space,
root-label map, or bound on the original ranks is needed. -/
theorem forest_of_root_reassignment {p next : Q → Q} (hF : Forest p)
    (hunchanged : ∀ q, p q ≠ q → next q = p q)
    (hroots : ∀ q, p q = q → p (next q) = next q ∧ next (next q) = next q) :
    Forest next := by
  obtain ⟨rank, hRank⟩ := hF
  refine ⟨fun q => if p q = q then (if next q = q then 0 else 1) else rank q + 2, ?_⟩
  intro q hn
  by_cases hq : p q = q
  · have hr := hroots q hq
    simp [hq, hn, hr.1, hr.2]
  · rw [hunchanged q hq]
    by_cases hp : p (p q) = p q
    · simp only [hp, ite_true, hq, ite_false]
      split_ifs <;> omega
    · simpa only [hp, ite_false, hq] using Nat.add_lt_add_right (hRank q hq) 2

omit [Fintype Q] in
/-- Linking current roots within a batch preserves the rooted-forest property. -/
theorem contract_forest {p rho : Q → Q} (hF : Forest p) (_hR : RootMap p rho)
    (C : Finset Q) (u : Q) (hu : u ∈ C) (hC : ∀ v ∈ C, p v = v) :
    Forest (contract p C u) := by
  apply forest_of_root_reassignment hF
  · intro q hq
    have hn : q ∉ C := fun hc => hq (hC q hc)
    simp [contract, hn]
  · intro q hq
    by_cases hc : q ∈ C <;> simp [contract, hc, hu, hq, hC u hu]

omit [Fintype Q] in
/-- Simultaneous links from old roots to the representatives of their new
components. Nonroot parent entries are left in place. -/
def relink (p next : Q → Q) : Q → Q :=
  fun q => if p q = q then next q else p q

omit [Fintype Q] in
def linkBatch (p next : Q → Q) (active : Finset Q) : Q → Q :=
  fun q => if q ∈ active then next q else p q

omit [Fintype Q] in
theorem relink_rootMap {p rho next : Q → Q} (hR : RootMap p rho)
    (hid : ∀ q, next (next q) = next q) (hold : ∀ q, p (next q) = next q)
    (hcoarse : ∀ q, next (rho q) = next q) : RootMap (relink p next) next := by
  have hparent : ∀ q, next (p q) = next q := by
    intro q
    rw [← hcoarse (p q), (hR q).2.1, hcoarse q]
  intro q
  refine ⟨?_, ?_, ?_⟩
  · simp only [relink, hold q, ite_true, hid q]
  · by_cases hq : p q = q
    · simp only [relink, ite_eq_left hq, hid q]
    · simp only [relink, ite_eq_right hq, hparent q]
  · intro hq
    by_cases hp : p q = q
    · simpa only [relink, ite_eq_left hp] using hq
    · exact False.elim (hp (by simpa only [relink, ite_eq_right hp] using hq))

omit [Fintype Q] in
/-- A batch can retire many components at once, without any union-by-rank
rule. A new rank proves the resulting parent graph is still a forest. -/
theorem relink_forest {p rho next : Q → Q} (hF : Forest p) (_hR : RootMap p rho)
    (hid : ∀ q, next (next q) = next q) (hold : ∀ q, p (next q) = next q)
    (_hcoarse : ∀ q, next (rho q) = next q) : Forest (relink p next) := by
  apply forest_of_root_reassignment hF
  · intro q hq
    simp [relink, hq]
  · intro q hq
    simp [relink, hq, hold q, hid q]

omit [Fintype Q] in
theorem linkBatch_eq_relink {p next : Q → Q} {active : Finset Q}
    (hactive : ∀ q ∈ active, p q = q)
    (hinactive : ∀ q, p q = q → q ∉ active → next q = q) :
    linkBatch p next active = relink p next := by
  funext q
  by_cases hq : q ∈ active
  · simp only [linkBatch, ite_eq_left hq, relink, hactive q hq, ite_true]
  · by_cases hp : p q = q
    · simp only [linkBatch, ite_eq_right hq, relink, hp, ite_true, hinactive q hp hq]
    · simp only [linkBatch, ite_eq_right hq, relink, ite_eq_right hp]

omit [Fintype Q] in
theorem linkBatch_rootMap {p rho next : Q → Q} {active : Finset Q}
    (hR : RootMap p rho) (hid : ∀ q, next (next q) = next q)
    (hold : ∀ q, p (next q) = next q) (hcoarse : ∀ q, next (rho q) = next q)
    (hactive : ∀ q ∈ active, p q = q)
    (hinactive : ∀ q, p q = q → q ∉ active → next q = q) :
    RootMap (linkBatch p next active) next := by
  rw [linkBatch_eq_relink hactive hinactive]
  exact relink_rootMap hR hid hold hcoarse

omit [Fintype Q] in
theorem linkBatch_forest {p rho next : Q → Q} {active : Finset Q}
    (hF : Forest p) (hR : RootMap p rho) (hid : ∀ q, next (next q) = next q)
    (hold : ∀ q, p (next q) = next q) (hcoarse : ∀ q, next (rho q) = next q)
    (hactive : ∀ q ∈ active, p q = q)
    (hinactive : ∀ q, p q = q → q ∉ active → next q = q) :
    Forest (linkBatch p next active) := by
  rw [linkBatch_eq_relink hactive hinactive]
  exact relink_forest hF hR hid hold hcoarse

end CompleteReachability.Representative
