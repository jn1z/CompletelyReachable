import CompleteReachability.ClosureImplementationDetach

namespace CompleteReachability.ClosureImplementation

universe u
variable {Q : Type u} [DecidableEq Q]

/-- The class relation represented by a (fully resolved) root map. -/
def rootSetoid (root : Q → Q) : Setoid Q := Setoid.ker root

def IsActive (pending : List (Q × Q)) (q : Q) : Prop :=
  (∃ pair ∈ pending, pair.1 = q) ∨ (∃ pair ∈ pending, pair.2 = q)

/-- Interface of the connected-component search on pending undirected edges.
A component chooses one existing root and records the actual discovery
order. `PendingSearch.searchComponents` derives every field from the
Work/Equalities loop; no permutation-closure result is assumed here. -/
structure Components (root : Q → Q) (pending : List (Q × Q)) where
  next : Q → Q
  related : ∀ x, pendingSetoid (rootSetoid root) pending x (next x)
  constant : ∀ x y, pendingSetoid (rootSetoid root) pending x y → next x = next y
  oldRoot : ∀ x, root (next x) = next x
  vertices : List Q
  vertices_nodup : vertices.Nodup
  vertices_active : ∀ q, q ∈ vertices ↔ IsActive pending q

variable {root : Q → Q} {pending : List (Q × Q)}

omit [DecidableEq Q] in
theorem Components.kernel (c : Components root pending) (x y : Q) :
    pendingSetoid (rootSetoid root) pending x y ↔ c.next x = c.next y := by
  constructor
  · exact c.constant x y
  · intro h
    exact (pendingSetoid (rootSetoid root) pending).trans (c.related x)
      (h ▸ (pendingSetoid (rootSetoid root) pending).symm (c.related y))

omit [DecidableEq Q] in
theorem Components.idempotent (c : Components root pending) (x : Q) :
    c.next (c.next x) = c.next x := (c.constant _ _ (c.related x)).symm

omit [DecidableEq Q] in
theorem Components.old_eq (c : Components root pending)
    (hroot : (∀ x, root (root x) = root x)) (x : Q) : c.next (root x) = c.next x :=
  c.constant _ _ (le_pendingSetoid _ _ (hroot x))


def PendingRoots (root : Q → Q) (pending : List (Q × Q)) : Prop :=
  ∀ pair ∈ pending, root pair.1 = pair.1 ∧ root pair.2 = pair.2 ∧ pair.1 ≠ pair.2

def active (pending : List (Q × Q)) : Finset Q :=
  (pending.map Prod.fst ++ pending.map Prod.snd).toFinset

theorem mem_active {q : Q} : q ∈ active pending ↔
    (∃ pair ∈ pending, pair.1 = q) ∨ (∃ pair ∈ pending, pair.2 = q) := by
  simp [active]

theorem active_root (h : PendingRoots root pending) {q : Q} (hq : q ∈ active pending) :
    root q = q := by
  rcases mem_active.mp hq with ⟨pair, hp, rfl⟩ | ⟨pair, hp, rfl⟩
  · exact (h pair hp).1
  · exact (h pair hp).2.1

/-- Existence does not require a permutation-closure oracle: select a member
of each ordinary quotient class, then its old root.  The concrete Work/Equalities search below realizes the same interface
with its own first-discovered representatives and FIFO vertex order. -/
noncomputable def components (root : Q → Q) (hroot : (∀ x, root (root x) = root x))
    (pending : List (Q × Q)) : Components root pending := by
  let C := pendingSetoid (rootSetoid root) pending
  let f := fun x => root ((Quotient.mk C x).out)
  have hout (x : Q) : C x ((Quotient.mk C x).out) := by
    apply Quotient.exact
    exact (Quotient.out_eq _).symm
  refine ⟨f, ?_, ?_, ?_, (active pending).toList, Finset.nodup_toList _, ?_⟩
  · intro x
    exact C.trans (hout x) (le_pendingSetoid _ _ (hroot _).symm)
  · intro x y h
    have hq : Quotient.mk C x = Quotient.mk C y := Quotient.sound h
    exact congrArg (fun q : Quotient C => root q.out) hq
  · exact fun x => hroot _
  · intro q
    simpa only [Finset.mem_toList, IsActive] using (mem_active (pending := pending) (q := q))


theorem Components.mem_vertices (c : Components root pending) (q : Q) :
    q ∈ c.vertices ↔ q ∈ active pending :=
  (c.vertices_active q).trans mem_active.symm

theorem Components.vertices_length (c : Components root pending) :
    c.vertices.length = (active pending).card := by
  rw [← List.toFinset_card_of_nodup c.vertices_nodup]
  congr 1
  ext q
  exact List.mem_toFinset.trans (c.mem_vertices q)

theorem Components.inactive_fixed (c : Components root pending)
    (hp : PendingRoots root pending)
    {q : Q} (hq : root q = q) (hinactive : q ∉ active pending) : c.next q = q := by
  let T : Setoid Q :=
    ⟨fun x y => root x = q ↔ root y = q,
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩⟩
  have hle : pendingSetoid (rootSetoid root) pending ≤ T := by
    apply pendingSetoid_le
    · intro x y h
      change root x = root y at h
      change (root x = q ↔ root y = q)
      rw [h]
    · rintro ⟨x, y⟩ h
      have hx : root x = x := (hp (x, y) h).1
      have hy : root y = y := (hp (x, y) h).2.1
      have hxn : x ≠ q := by
        intro heq
        exact hinactive (mem_active.mpr (Or.inl ⟨(x, y), h, heq⟩))
      have hyn : y ≠ q := by
        intro heq
        exact hinactive (mem_active.mpr (Or.inr ⟨(x, y), h, heq⟩))
      change (root x = q ↔ root y = q)
      simp [hx, hy, hxn, hyn]
  have h := (hle (c.related q)).mp hq
  exact (c.oldRoot q).symm.trans h

variable [Fintype Q]

def roots (root : Q → Q) : Finset Q := Finset.univ.filter (fun q => root q = q)

def retired (c : Components root pending) : Finset Q :=
  (roots root).filter (fun q => c.next q ≠ q)

noncomputable def emitted (c : Components root pending) : List (Q × Q) :=
  (retired c).toList.flatMap (fun q => [(c.next q, q), (q, c.next q)])

theorem mem_emitted {c : Components root pending} {x y : Q} : (x, y) ∈ emitted c ↔
    ∃ q ∈ retired c, (x = c.next q ∧ y = q) ∨ (x = q ∧ y = c.next q) := by
  simp [emitted, List.mem_flatMap, Prod.mk.injEq]

theorem emitted_symmetric (c : Components root pending) {x y : Q}
    (h : (x, y) ∈ emitted c) : (y, x) ∈ emitted c := by
  obtain ⟨q, hq, h | h⟩ := mem_emitted.mp h
  · exact mem_emitted.mpr ⟨q, hq, Or.inr ⟨h.2, h.1⟩⟩
  · exact mem_emitted.mpr ⟨q, hq, Or.inl ⟨h.2, h.1⟩⟩

theorem emitted_internal (c : Components root pending) {x y : Q}
    (h : (x, y) ∈ emitted c) : pendingSetoid (rootSetoid root) pending x y := by
  obtain ⟨q, hq, h | h⟩ := mem_emitted.mp h
  · rw [h.1, h.2]
    exact (pendingSetoid _ _).symm (c.related q)
  · rw [h.1, h.2]
    exact c.related q

/-- Bidirectional stars connect exactly the classes found by Components. -/
theorem emitted_exact (c : Components root pending) (hroot : (∀ x, root (root x) = root x)) :
    pendingSetoid (rootSetoid root) (emitted c) =
      pendingSetoid (rootSetoid root) pending := by
  apply le_antisymm
  · exact pendingSetoid_le (le_pendingSetoid _ _) (fun _ h => emitted_internal c h)
  · let T := pendingSetoid (rootSetoid root) (emitted c)
    have hpath (x : Q) : T x (c.next x) := by
      have hold : T x (root x) := le_pendingSetoid _ _ (hroot x).symm
      apply T.trans hold
      rw [← c.old_eq hroot x]
      by_cases heq : c.next (root x) = root x
      · rw [heq]
      · apply pair_pendingSetoid
        apply mem_emitted.mpr
        refine ⟨root x, ?_, Or.inr ⟨rfl, rfl⟩⟩
        simp [retired, roots, hroot x, heq]
    intro x y hxy
    exact T.trans (hpath x) ((c.constant x y hxy) ▸ T.symm (hpath y))

theorem emitted_length (c : Components root pending) :
    (emitted c).length = 2 * (retired c).card := by
  simp [emitted, Nat.mul_comm]

theorem roots_next_subset (c : Components root pending) : roots c.next ⊆ roots root := by
  intro q hq
  have hq' : c.next q = q := (Finset.mem_filter.mp hq).2
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hq' ▸ c.oldRoot q

theorem roots_partition (c : Components root pending) :
    (roots c.next).card + (retired c).card = (roots root).card := by
  have heq : retired c = roots root \ roots c.next := by
    ext q
    simp [retired, roots]
  rw [heq, Nat.add_comm, Finset.card_sdiff_of_subset (roots_next_subset c)]
  exact Nat.sub_add_cancel (Finset.card_le_card (roots_next_subset c))

/-- Every processed component has at least two roots.  Its surviving root
is charged to an adjacent retired root; retired roots charge themselves. -/
theorem active_card_le_twice_retired (c : Components root pending)
    (hp : PendingRoots root pending) : (active pending).card ≤ 2 * (retired c).card := by
  have hsub : active pending ⊆ retired c ∪ (retired c).image c.next := by
    intro q hq
    by_cases hfixed : c.next q = q
    · apply Finset.mem_union_right
      rcases mem_active.mp hq with ⟨pair, he, hqe⟩ | ⟨pair, he, hqe⟩
      · have hsame := c.constant _ _ (pair_pendingSetoid (rootSetoid root) he)
        have hnext : c.next pair.2 = q := hsame.symm.trans ((congrArg c.next hqe).trans hfixed)
        have hne : c.next pair.2 ≠ pair.2 := by
          intro h
          exact (hp pair he).2.2 (hqe.trans (hnext.symm.trans h))
        apply Finset.mem_image.mpr
        exact ⟨pair.2, by simp [retired, roots, (hp pair he).2.1, hne], hnext⟩
      · have hsame := c.constant _ _ (pair_pendingSetoid (rootSetoid root) he)
        have hnext : c.next pair.1 = q := hsame.trans ((congrArg c.next hqe).trans hfixed)
        have hne : c.next pair.1 ≠ pair.1 := by
          intro h
          exact (hp pair he).2.2 ((h.symm.trans hnext).trans hqe.symm)
        apply Finset.mem_image.mpr
        exact ⟨pair.1, by simp [retired, roots, (hp pair he).1, hne], hnext⟩
    · apply Finset.mem_union_left
      simp [retired, roots, active_root hp hq, hfixed]
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (retired c) ((retired c).image c.next)
  have h₃ := Finset.card_image_le (s := retired c) (f := c.next)
  omega

/-- Any nonempty valid pending list eliminates at least one old root.
The same charging inequality that bounds batch work also gives termination. -/
theorem roots_decrease (c : Components root pending) (hp : PendingRoots root pending)
    (hne : pending ≠ []) : (roots c.next).card < (roots root).card := by
  obtain ⟨pair, hpair⟩ := List.exists_mem_of_ne_nil pending hne
  have hactive : 0 < (active pending).card := Finset.card_pos.mpr
    ⟨pair.1, mem_active.mpr (Or.inl ⟨pair, hpair, rfl⟩)⟩
  have hbound := active_card_le_twice_retired c hp
  have hparts := roots_partition c
  omega

end CompleteReachability.ClosureImplementation
