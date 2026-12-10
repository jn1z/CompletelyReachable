import CompleteReachability.ClosureImplementation

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

def Compatible (P : Label → Equiv.Perm Q) (S : Setoid Q) (m : Machine Q Label) : Prop :=
  ∀ e, Stored m e → S (P e.label e.source) e.target

def PendingSound (S : Setoid Q) (pending : List (Q × Q)) : Prop :=
  ∀ pair ∈ pending, S pair.1 pair.2

theorem addPair_sound {S : Setoid Q} {pending : List (Q × Q)}
    (h : PendingSound S pending) {x y : Q} (hxy : S x y) :
    PendingSound S (addPair pending x y) := by
  unfold addPair
  split
  · exact h
  · intro pair hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hxy
    · exact h pair hp

/-- Both conflict branches preserve every invariant equivalence containing
the input pairs; no unwanted identification is introduced by the slots. -/
theorem restore_sound {P : Label → Equiv.Perm Q} {S : Setoid Q}
    (hstable : PermutationFold.Stable P S) {m : Machine Q Label}
    (hm : Reciprocal m) (hcompat : Compatible P S m) (hpending : PendingSound S m.pending)
    (e : Transition Q Label) (he : S (P e.label e.source) e.target) :
    Compatible P S (restore m e) ∧ PendingSound S (restore m e).pending := by
  unfold restore
  split
  · rename_i z hz
    refine ⟨hcompat, addPair_sound hpending ?_⟩
    exact S.trans (S.symm he) (hcompat ⟨e.label, e.source, z⟩ hz)
  · rename_i hout
    split
    · rename_i z hz
      refine ⟨hcompat, addPair_sound hpending ?_⟩
      exact (hstable e.label e.source z).mpr
        (S.trans he (S.symm (hcompat ⟨e.label, z, e.target⟩ ((hm _ _ _).mpr hz))))
    · refine ⟨?_, hpending⟩
      intro f hf
      rcases (install_stored_iff m e f hout).mp hf with hf | rfl
      · exact hcompat f hf
      · exact he

def restoreAll : Machine Q Label → List (Transition Q Label) → Machine Q Label
  | m, [] => m
  | m, e :: rest => restoreAll (restore m e) rest

theorem restoreAll_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (records : List (Transition Q Label)) : Reciprocal (restoreAll m records) := by
  induction records generalizing m with
  | nil => exact hm
  | cons e rest ih => exact ih (restore_reciprocal hm e)

theorem restoreAll_pending_mono (m : Machine Q Label) (records : List (Transition Q Label)) :
    ∀ pair ∈ m.pending, pair ∈ (restoreAll m records).pending := by
  induction records generalizing m with
  | nil => exact fun _ h => h
  | cons e rest ih =>
      intro pair hp
      exact ih _ pair (restore_pending_mono m e pair hp)

theorem restoreAll_sound {P : Label → Equiv.Perm Q} {S : Setoid Q}
    (hstable : PermutationFold.Stable P S) {m : Machine Q Label}
    (hm : Reciprocal m) (hcompat : Compatible P S m) (hpending : PendingSound S m.pending)
    (records : List (Transition Q Label))
    (hrecords : ∀ e ∈ records, S (P e.label e.source) e.target) :
    Compatible P S (restoreAll m records) ∧ PendingSound S (restoreAll m records).pending := by
  induction records generalizing m with
  | nil => exact ⟨hcompat, hpending⟩
  | cons e rest ih =>
      have hstep := restore_sound hstable hm hcompat hpending e (hrecords e List.mem_cons_self)
      exact ih (restore_reciprocal hm e) hstep.1 hstep.2
        (fun f hf => hrecords f (List.mem_cons_of_mem e hf))

/-- The transition-image invariant survives a whole record list, with
pending equalities changing after each individual conflict. -/
theorem restoreAll_images {m : Machine Q Label} (hm : Reciprocal m)
    (R : Setoid Q) (original : Transition Q Label → Prop)
    (records : List (Transition Q Label))
    (himages : ImageEq (pendingSetoid R m.pending) original
      (fun e => Stored m e ∨ e ∈ records)) :
    ImageEq (pendingSetoid R (restoreAll m records).pending) original
      (Stored (restoreAll m records)) := by
  induction records generalizing m with
  | nil => simpa [restoreAll] using himages
  | cons e rest ih =>
      have hmono : pendingSetoid R m.pending ≤ pendingSetoid R (restore m e).pending :=
        pendingSetoid_mono le_rfl (restore_pending_mono m e)
      have hstep := imageEq_union (V := fun f => f ∈ rest) (restore_image hm R e)
      have hstep' : ImageEq (pendingSetoid R (restore m e).pending)
          (fun f => Stored m f ∨ f ∈ e :: rest)
          (fun f => Stored (restore m e) f ∨ f ∈ rest) := by
        simpa only [List.mem_cons, or_assoc] using hstep
      exact ih (restore_reciprocal hm e) ((himages.mono hmono).trans hstep')

def Original (P : Label → Equiv.Perm Q) (e : Transition Q Label) : Prop :=
  P e.label e.source = e.target

def Rooted (root : Q → Q) (m : Machine Q Label) : Prop :=
  ∀ e, Stored m e → root e.source = e.source ∧ root e.target = e.target

theorem restore_stored_origin (m : Machine Q Label) (e f : Transition Q Label)
    (hf : Stored (restore m e) f) : Stored m f ∨ f = e := by
  unfold restore at hf
  split at hf
  · exact Or.inl hf
  · rename_i hout
    split at hf
    · exact Or.inl hf
    · exact (install_stored_iff m e f hout).mp hf

theorem restoreAll_stored_origin (m : Machine Q Label) (records : List (Transition Q Label))
    (f : Transition Q Label) (hf : Stored (restoreAll m records) f) :
    Stored m f ∨ f ∈ records := by
  induction records generalizing m with
  | nil => exact Or.inl hf
  | cons e rest ih =>
      rcases ih _ hf with h | h
      · rcases restore_stored_origin m e f h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · exact Or.inr (List.mem_cons_of_mem e h)

theorem restore_rooted {root : Q → Q} {m : Machine Q Label} (hm : Rooted root m)
    (e : Transition Q Label)
    (he : root e.source = e.source ∧ root e.target = e.target) :
    Rooted root (restore m e) := by
  intro f hf
  rcases restore_stored_origin m e f hf with hf | rfl
  · exact hm f hf
  · exact he

theorem restoreAll_rooted {root : Q → Q} {m : Machine Q Label} (hm : Rooted root m)
    (records : List (Transition Q Label))
    (hrecords : ∀ e ∈ records, root e.source = e.source ∧ root e.target = e.target) :
    Rooted root (restoreAll m records) := by
  intro f hf
  rcases restoreAll_stored_origin m records f hf with hf | hf
  · exact hm f hf
  · exact hrecords f hf

omit [DecidableEq Q] in
theorem pendingSetoid_nil (R : Setoid Q) : pendingSetoid R [] = R := by
  apply eq_of_forall_ge_iff
  intro S
  simp only [pendingSetoid_le_iff, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]

omit [DecidableEq Q] [DecidableEq Label] in
/-- At quiescence the represented original transitions force every root's
outgoing slot to contain the true image root. -/
theorem quotient_slots {P : Label → Equiv.Perm Q} {R : Setoid Q}
    {root : Q → Q} {m : Machine Q Label}
    (hroot : ∀ x y, R x y ↔ root x = root y)
    (hrooted : Rooted root m)
    (himages : ImageIncl R (Original P) (Stored m)) (b : Label) (x : Q) :
    m.out (b, root x) = some (root (P b x)) := by
  obtain ⟨f, hf, hb, hx, hy⟩ := himages ⟨b, x, P b x⟩ rfl
  have hfixed := hrooted f hf
  have hsource : root x = f.source := ((hroot _ _).mp hx).trans hfixed.1
  have htarget : root (P b x) = f.target := ((hroot _ _).mp hy).trans hfixed.2
  change b = f.label at hb
  rw [hsource, htarget, hb]
  exact hf

omit [DecidableEq Q] [DecidableEq Label] in
/-- The slot and image invariants imply stability; it is not assumed in the
definition of a terminal machine. -/
theorem terminal_stable {P : Label → Equiv.Perm Q} {R : Setoid Q}
    {root : Q → Q} {m : Machine Q Label}
    (hm : Reciprocal m) (hroot : ∀ x y, R x y ↔ root x = root y)
    (hrooted : Rooted root m)
    (himages : ImageIncl R (Original P) (Stored m)) : PermutationFold.Stable P R := by
  intro b x y
  have hx := quotient_slots hroot hrooted himages b x
  have hy := quotient_slots hroot hrooted himages b y
  constructor
  · intro hxy
    have hxy' := (hroot x y).mp hxy
    rw [hxy'] at hx
    exact (hroot _ _).mpr (Option.some.inj (hx.symm.trans hy))
  · intro hxy
    have hx' := (hm _ _ _).mp hx
    have hy' := (hm _ _ _).mp hy
    have hxy' := (hroot _ _).mp hxy
    rw [hxy'] at hx'
    exact (hroot _ _).mpr (Option.some.inj (hx'.symm.trans hy'))

omit [DecidableEq Q] [DecidableEq Label] in
/-- Combining proved terminal stability with the preserved soundness and seed
relations yields the exact least closure. -/
theorem terminal_exact_closure {P : Label → Equiv.Perm Q} {E : Q → Q → Prop}
    {R : Setoid Q} {root : Q → Q} {m : Machine Q Label}
    (hm : Reciprocal m) (hroot : ∀ x y, R x y ↔ root x = root y)
    (hrooted : Rooted root m)
    (himages : ImageIncl R (Original P) (Stored m))
    (hsound : R ≤ PermutationFold.closure P E)
    (hseed : ∀ x y, E x y → R x y) : R = PermutationFold.closure P E :=
  le_antisymm hsound
    (PermutationFold.closure_le (terminal_stable hm hroot hrooted himages) hseed)

end CompleteReachability.ClosureImplementation
