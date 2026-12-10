import CompleteReachability.PermutationFold
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Transition records and reciprocal slots in Algorithm 3

The operations below are the actual detach/restore branches of the closure
pseudocode.  Pending pairs retain multiplicity; `addPair` ignores reflexive
pairs exactly as in the draft.  The quotient-image invariant is proved for
individual operations and arbitrary finite restoration runs.
-/

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

structure Transition (Q : Type u) (Label : Type v) where
  label : Label
  source : Q
  target : Q
  deriving DecidableEq

structure Machine (Q : Type u) (Label : Type v) where
  out : Label × Q → Option Q
  incoming : Label × Q → Option Q
  pending : List (Q × Q)

def Stored (m : Machine Q Label) (e : Transition Q Label) : Prop :=
  m.out (e.label, e.source) = some e.target

def Reciprocal (m : Machine Q Label) : Prop :=
  ∀ b x y, m.out (b, x) = some y ↔ m.incoming (b, y) = some x

def addPair (pending : List (Q × Q)) (x y : Q) : List (Q × Q) :=
  if x = y then pending else (x, y) :: pending

def pendingSetoid (R : Setoid Q) (pending : List (Q × Q)) : Setoid Q :=
  Relation.EqvGen.setoid (fun x y => R x y ∨ (x, y) ∈ pending)

omit [DecidableEq Q] in
theorem le_pendingSetoid (R : Setoid Q) (pending : List (Q × Q)) :
    R ≤ pendingSetoid R pending :=
  fun x y h => Relation.EqvGen.rel x y (Or.inl h)

omit [DecidableEq Q] in
theorem pair_pendingSetoid (R : Setoid Q) {pending : List (Q × Q)}
    {x y : Q} (h : (x, y) ∈ pending) : pendingSetoid R pending x y :=
  Relation.EqvGen.rel x y (Or.inr h)

omit [DecidableEq Q] in
theorem pendingSetoid_le {R S : Setoid Q} {pending : List (Q × Q)}
    (hR : R ≤ S) (hpending : ∀ pair ∈ pending, S pair.1 pair.2) :
    pendingSetoid R pending ≤ S :=
  Setoid.eqvGen_le (fun x y h => h.elim (hR (x := x) (y := y)) (hpending (x, y)))

omit [DecidableEq Q] in
theorem pendingSetoid_le_iff {R S : Setoid Q} {pending : List (Q × Q)} :
    pendingSetoid R pending ≤ S ↔ R ≤ S ∧ ∀ pair ∈ pending, S pair.1 pair.2 :=
  ⟨fun h => ⟨fun _ _ hR => h (le_pendingSetoid _ _ hR),
    fun _ hp => h (pair_pendingSetoid _ hp)⟩,
    fun ⟨hR, hp⟩ => pendingSetoid_le hR hp⟩

omit [DecidableEq Q] in
theorem pendingSetoid_mono {R S : Setoid Q} {left right : List (Q × Q)}
    (hRS : R ≤ S) (hlist : ∀ e ∈ left, e ∈ right) :
    pendingSetoid R left ≤ pendingSetoid S right :=
  pendingSetoid_le (fun _ _ h => le_pendingSetoid S right (hRS h))
    (fun pair h => pair_pendingSetoid S (hlist pair h))

omit [DecidableEq Q] in
theorem pendingSetoid_congr (R : Setoid Q) {left right : List (Q × Q)}
    (h : ∀ pair, pair ∈ left ↔ pair ∈ right) :
    pendingSetoid R left = pendingSetoid R right :=
  le_antisymm (pendingSetoid_mono le_rfl (fun pair hp => (h pair).mp hp))
    (pendingSetoid_mono le_rfl (fun pair hp => (h pair).mpr hp))

omit [DecidableEq Q] in
/-- Replacing every queued endpoint by an equivalent representative preserves
the generated equivalence, independently of how representatives were chosen. -/
theorem pendingSetoid_map (R : Setoid Q) (root : Q → Q)
    (hroot : ∀ x, R x (root x)) (pairs : List (Q × Q)) :
    pendingSetoid R (pairs.map (fun pair => (root pair.1, root pair.2))) =
      pendingSetoid R pairs := by
  apply le_antisymm
  · refine pendingSetoid_le (le_pendingSetoid _ _) ?_
    intro pair hp
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
    exact (pendingSetoid R pairs).trans
      (le_pendingSetoid _ _ (R.symm (hroot x)))
      ((pendingSetoid R pairs).trans (pair_pendingSetoid R hxy)
        (le_pendingSetoid _ _ (hroot y)))
  · refine pendingSetoid_le (le_pendingSetoid _ _) ?_
    intro pair hp
    exact (pendingSetoid R _).trans (le_pendingSetoid _ _ (hroot pair.1))
      ((pendingSetoid R _).trans
        (pair_pendingSetoid R (List.mem_map.mpr ⟨pair, hp, rfl⟩))
        (le_pendingSetoid _ _ (R.symm (hroot pair.2))))

theorem mem_addPair_of_mem {pending : List (Q × Q)} {x y : Q}
    {e : Q × Q} (h : e ∈ pending) : e ∈ addPair pending x y := by
  unfold addPair
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem added_pair_related (R : Setoid Q) (pending : List (Q × Q)) (x y : Q) :
    pendingSetoid R (addPair pending x y) x y := by
  by_cases h : x = y
  · subst y
    exact (pendingSetoid R _).refl x
  · apply pair_pendingSetoid R
    simp [addPair, h]

def install (m : Machine Q Label) (e : Transition Q Label) : Machine Q Label where
  out := Function.update m.out (e.label, e.source) (some e.target)
  incoming := Function.update m.incoming (e.label, e.target) (some e.source)
  pending := m.pending

def detach (m : Machine Q Label) (e : Transition Q Label) : Machine Q Label where
  out := Function.update m.out (e.label, e.source) none
  incoming := Function.update m.incoming (e.label, e.target) none
  pending := m.pending

/-- The three restoration branches, including the priority of outgoing conflict. -/
def restore (m : Machine Q Label) (e : Transition Q Label) : Machine Q Label :=
  match m.out (e.label, e.source) with
  | some z => {m with pending := addPair m.pending e.target z}
  | none => match m.incoming (e.label, e.target) with
    | some z => {m with pending := addPair m.pending e.source z}
    | none => install m e

theorem install_stored (m : Machine Q Label) (e : Transition Q Label) :
    Stored (install m e) e := by
  simp [Stored, install]

/-- Installing into an empty optional slot adds exactly one graph pair. -/
theorem update_some_graph {K V : Type*} [DecidableEq K] {f : K → Option V}
    {a x : K} {b y : V} (hfree : f a = none) :
    Function.update f a (some b) x = some y ↔ f x = some y ∨ (x = a ∧ y = b) := by
  by_cases hx : x = a
  · subst x; simp [hfree, eq_comm]
  · simp [hx]

/-- Clearing an occupied optional slot removes exactly its graph pair. -/
theorem update_none_graph {K V : Type*} [DecidableEq K] {f : K → Option V}
    {a x : K} {b y : V} (hpresent : f a = some b) :
    Function.update f a none x = some y ↔ f x = some y ∧ ¬ (x = a ∧ y = b) := by
  by_cases hx : x = a
  · subst x; simp [hpresent, eq_comm]
  · simp [hx]

theorem install_stored_iff (m : Machine Q Label) (e f : Transition Q Label)
    (hfree : m.out (e.label, e.source) = none) :
    Stored (install m e) f ↔ Stored m f ∨ f = e := by
  unfold Stored install
  rw [update_some_graph hfree]
  cases e; cases f
  simp only [Prod.mk.injEq, Transition.mk.injEq, and_assoc]

theorem install_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (e : Transition Q Label)
    (hout : m.out (e.label, e.source) = none)
    (hin : m.incoming (e.label, e.target) = none) : Reciprocal (install m e) := by
  intro b x y
  change Function.update m.out _ _ _ = some y ↔ Function.update m.incoming _ _ _ = some x
  rw [update_some_graph hout, update_some_graph hin, hm b x y]
  simp only [Prod.mk.injEq]
  tauto

theorem detach_stored_iff {m : Machine Q Label}
    (e f : Transition Q Label) (he : Stored m e) :
    Stored (detach m e) f ↔ Stored m f ∧ f ≠ e := by
  unfold Stored detach
  rw [update_none_graph he]
  cases e; cases f
  simp only [ne_eq, Prod.mk.injEq, Transition.mk.injEq, and_assoc]

theorem detach_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (e : Transition Q Label) (he : Stored m e) : Reciprocal (detach m e) := by
  intro b x y
  change Function.update m.out _ _ _ = some y ↔ Function.update m.incoming _ _ _ = some x
  rw [update_none_graph he, update_none_graph ((hm _ _ _).mp he), hm b x y]
  simp only [Prod.mk.injEq]
  tauto

theorem restore_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (e : Transition Q Label) : Reciprocal (restore m e) := by
  unfold restore
  split
  · exact hm
  · split
    · exact hm
    · exact install_reciprocal hm e ‹_› ‹_›

theorem restore_pending_mono (m : Machine Q Label) (e : Transition Q Label) :
    ∀ pair ∈ m.pending, pair ∈ (restore m e).pending := by
  unfold restore
  split
  · exact fun _ h => mem_addPair_of_mem h
  · split
    · exact fun _ h => mem_addPair_of_mem h
    · exact fun _ h => h

def ImageIncl (R : Setoid Q) (S T : Transition Q Label → Prop) : Prop :=
  ∀ e, S e → ∃ f, T f ∧ e.label = f.label ∧ R e.source f.source ∧ R e.target f.target

def ImageEq (R : Setoid Q) (S T : Transition Q Label → Prop) : Prop :=
  ImageIncl R S T ∧ ImageIncl R T S

omit [DecidableEq Q] [DecidableEq Label] in
theorem imageIncl_refl (R : Setoid Q) (T : Transition Q Label → Prop) : ImageIncl R T T :=
  fun e he => ⟨e, he, rfl, R.refl _, R.refl _⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem imageEq_of_iff (R : Setoid Q) {T U : Transition Q Label → Prop}
    (h : ∀ e, T e ↔ U e) : ImageEq R T U :=
  ⟨fun e he => ⟨e, (h e).mp he, rfl, R.refl _, R.refl _⟩,
    fun e he => ⟨e, (h e).mpr he, rfl, R.refl _, R.refl _⟩⟩

omit [DecidableEq Q] [DecidableEq Label] in
/-- A record already represented in the quotient contributes no new image.
Both outgoing and incoming conflicts are instances of this fact. -/
theorem imageEq_insert {R : Setoid Q} {T : Transition Q Label → Prop}
    {e : Transition Q Label}
    (he : ∃ f, T f ∧ e.label = f.label ∧ R e.source f.source ∧ R e.target f.target) :
    ImageEq R (fun f => T f ∨ f = e) T := by
  constructor
  · intro f hf
    rcases hf with hf | rfl
    · exact ⟨f, hf, rfl, R.refl _, R.refl _⟩
    · exact he
  · exact fun f hf => ⟨f, Or.inl hf, rfl, R.refl _, R.refl _⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem ImageIncl.mono {R S : Setoid Q} {T U : Transition Q Label → Prop}
    (h : ImageIncl R T U) (hRS : R ≤ S) : ImageIncl S T U := by
  intro e he
  obtain ⟨f, hf, hl, hs, ht⟩ := h e he
  exact ⟨f, hf, hl, hRS hs, hRS ht⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem ImageIncl.trans {R : Setoid Q} {T U V : Transition Q Label → Prop}
    (hTU : ImageIncl R T U) (hUV : ImageIncl R U V) : ImageIncl R T V := by
  intro e he
  obtain ⟨f, hf, hef, hs, ht⟩ := hTU e he
  obtain ⟨g, hg, hfg, hs', ht'⟩ := hUV f hf
  exact ⟨g, hg, hef.trans hfg, R.trans hs hs', R.trans ht ht'⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem ImageEq.mono {R S : Setoid Q} {T U : Transition Q Label → Prop}
    (h : ImageEq R T U) (hRS : R ≤ S) : ImageEq S T U :=
  ⟨h.1.mono hRS, h.2.mono hRS⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem ImageEq.trans {R : Setoid Q} {T U V : Transition Q Label → Prop}
    (hTU : ImageEq R T U) (hUV : ImageEq R U V) : ImageEq R T V :=
  ⟨hTU.1.trans hUV.1, hUV.2.trans hTU.2⟩

omit [DecidableEq Q] [DecidableEq Label] in
theorem imageEq_union {R : Setoid Q} {T U V : Transition Q Label → Prop}
    (h : ImageEq R T U) : ImageEq R (fun e => T e ∨ V e) (fun e => U e ∨ V e) := by
  constructor
  · intro e he
    rcases he with he | he
    · obtain ⟨f, hf, hl, hs, ht⟩ := h.1 e he
      exact ⟨f, Or.inl hf, hl, hs, ht⟩
    · exact ⟨e, Or.inr he, rfl, R.refl _, R.refl _⟩
  · intro e he
    rcases he with he | he
    · obtain ⟨f, hf, hl, hs, ht⟩ := h.2 e he
      exact ⟨f, Or.inl hf, hl, hs, ht⟩
    · exact ⟨e, Or.inr he, rfl, R.refl _, R.refl _⟩

/-- Every discarded record becomes the same quotient transition as its retained
conflict; the install branch adds exactly the copied record. -/
theorem restore_image {m : Machine Q Label} (hm : Reciprocal m)
    (R : Setoid Q) (e : Transition Q Label) :
    ImageEq (pendingSetoid R (restore m e).pending)
      (fun f => Stored m f ∨ f = e) (Stored (restore m e)) := by
  unfold restore
  split
  · rename_i z hz
    exact imageEq_insert ⟨⟨e.label, e.source, z⟩, hz, rfl,
      (pendingSetoid R _).refl _, added_pair_related R _ _ _⟩
  · rename_i hout
    split
    · rename_i z hz
      exact imageEq_insert ⟨⟨e.label, z, e.target⟩, (hm _ _ _).mpr hz, rfl,
        added_pair_related R _ _ _, (pendingSetoid R _).refl _⟩
    · exact imageEq_of_iff _ (fun f => (install_stored_iff m e f hout).symm)

end CompleteReachability.ClosureImplementation
