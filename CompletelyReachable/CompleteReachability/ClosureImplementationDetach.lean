import CompleteReachability.ClosureImplementationRun

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

structure Buffer (Q : Type u) (Label : Type v) where
  machine : Machine Q Label
  records : List (Transition Q Label)

def copyOut (b : Label) (v : Q) (s : Buffer Q Label) : Buffer Q Label :=
  match s.machine.out (b, v) with
  | none => s
  | some y => ⟨detach s.machine ⟨b, v, y⟩, ⟨b, v, y⟩ :: s.records⟩

def copyIn (b : Label) (v : Q) (s : Buffer Q Label) : Buffer Q Label :=
  match s.machine.incoming (b, v) with
  | none => s
  | some x => ⟨detach s.machine ⟨b, x, v⟩, ⟨b, x, v⟩ :: s.records⟩

def copyVertex (b : Label) (v : Q) (s : Buffer Q Label) : Buffer Q Label :=
  copyIn b v (copyOut b v s)

def copySlots : Buffer Q Label → List (Label × Q) → Buffer Q Label
  | s, [] => s
  | s, (b, v) :: rest => copySlots (copyVertex b v s) rest

/-- Copying only changes slots and the record buffer. This fact does not
require reciprocal slots or any semantic invariant of the machine. -/
theorem copySlots_pending_eq (s : Buffer Q Label) (visits : List (Label × Q)) :
    (copySlots s visits).machine.pending = s.machine.pending := by
  induction visits generalizing s with
  | nil => rfl
  | cons key rest ih =>
      rw [copySlots, ih]
      unfold copyVertex copyOut
      split <;> (unfold copyIn; split <;> rfl)

inductive DetachRun : Buffer Q Label → Buffer Q Label → Prop
  | refl (s) : DetachRun s s
  | step {s t : Buffer Q Label} (previous : DetachRun s t)
      (e : Transition Q Label) (present : Stored t.machine e) :
      DetachRun s ⟨detach t.machine e, e :: t.records⟩

theorem DetachRun.trans {s t z : Buffer Q Label}
    (hst : DetachRun s t) (htz : DetachRun t z) : DetachRun s z := by
  induction htz with
  | refl => exact hst
  | step previous e he ih => exact .step ih e he

theorem DetachRun.reciprocal {s t : Buffer Q Label}
    (hrun : DetachRun s t) (hs : Reciprocal s.machine) : Reciprocal t.machine := by
  induction hrun with
  | refl => exact hs
  | step previous e he ih => exact detach_reciprocal ih e he

theorem copyOut_run (s : Buffer Q Label) (b : Label) (v : Q) :
    DetachRun s (copyOut b v s) := by
  unfold copyOut
  split
  · exact .refl s
  · exact .step (.refl s) _ ‹_›

theorem copyIn_run {s : Buffer Q Label} (hs : Reciprocal s.machine) (b : Label) (v : Q) :
    DetachRun s (copyIn b v s) := by
  unfold copyIn
  split
  · exact .refl s
  · exact .step (.refl s) _ ((hs _ _ _).mpr ‹_›)

theorem copyVertex_run {s : Buffer Q Label} (hs : Reciprocal s.machine) (b : Label) (v : Q) :
    DetachRun s (copyVertex b v s) :=
  (copyOut_run s b v).trans (copyIn_run ((copyOut_run s b v).reciprocal hs) b v)

theorem copySlots_run {s : Buffer Q Label} (hs : Reciprocal s.machine)
    (visits : List (Label × Q)) : DetachRun s (copySlots s visits) := by
  induction visits generalizing s with
  | nil => exact .refl s
  | cons key rest ih =>
      have hfirst := copyVertex_run hs key.1 key.2
      exact hfirst.trans (ih (hfirst.reciprocal hs))

/-- Detaching only moves records: the entire represented transition relation
is exactly conserved, before taking any quotient. -/
theorem DetachRun.transitions {s t : Buffer Q Label}
    (hrun : DetachRun s t) :
    ∀ f, (Stored s.machine f ∨ f ∈ s.records) ↔
      (Stored t.machine f ∨ f ∈ t.records) := by
  induction hrun with
  | refl => exact fun _ => Iff.rfl
  | @step t previous e he ih =>
      intro f
      rw [ih f]
      rw [detach_stored_iff e f he, List.mem_cons]
      constructor
      · rintro (hf | hf)
        · by_cases hfe : f = e
          · exact Or.inr (Or.inl hfe)
          · exact Or.inl ⟨hf, hfe⟩
        · exact Or.inr (Or.inr hf)
      · rintro (⟨hf, _⟩ | hfe | hf)
        · exact Or.inl hf
        · subst f
          exact Or.inl he
        · exact Or.inr hf

theorem DetachRun.pending_eq {s t : Buffer Q Label} (hrun : DetachRun s t) :
    t.machine.pending = s.machine.pending := by
  induction hrun with
  | refl => rfl
  | step previous e he ih => exact ih

theorem detach_out_empty {m : Machine Q Label} {key : Label × Q}
    (h : m.out key = none) (e : Transition Q Label) : (detach m e).out key = none := by
  by_cases hk : key = (e.label, e.source)
  · simp [detach, hk]
  · simpa [detach, Function.update, hk] using h

theorem detach_in_empty {m : Machine Q Label} {key : Label × Q}
    (h : m.incoming key = none) (e : Transition Q Label) : (detach m e).incoming key = none := by
  by_cases hk : key = (e.label, e.target)
  · simp [detach, hk]
  · simpa [detach, Function.update, hk] using h

theorem DetachRun.out_empty {s t : Buffer Q Label} (h : DetachRun s t)
    {key : Label × Q} (hempty : s.machine.out key = none) : t.machine.out key = none := by
  induction h with
  | refl => exact hempty
  | step previous e he ih => exact detach_out_empty ih e

theorem DetachRun.in_empty {s t : Buffer Q Label} (h : DetachRun s t)
    {key : Label × Q} (hempty : s.machine.incoming key = none) :
    t.machine.incoming key = none := by
  induction h with
  | refl => exact hempty
  | step previous e he ih => exact detach_in_empty ih e

theorem copyOut_empty (s : Buffer Q Label) (b : Label) (v : Q) :
    (copyOut b v s).machine.out (b, v) = none := by
  unfold copyOut
  split
  · assumption
  · simp [detach]

theorem copyIn_empty (s : Buffer Q Label) (b : Label) (v : Q) :
    (copyIn b v s).machine.incoming (b, v) = none := by
  unfold copyIn
  split
  · assumption
  · simp [detach]

theorem copyVertex_empty {s : Buffer Q Label} (hs : Reciprocal s.machine) (b : Label) (v : Q) :
    (copyVertex b v s).machine.out (b, v) = none ∧
      (copyVertex b v s).machine.incoming (b, v) = none := by
  exact ⟨(copyIn_run ((copyOut_run s b v).reciprocal hs) b v).out_empty
    (copyOut_empty s b v), copyIn_empty (copyOut b v s) b v⟩

theorem copySlots_empty {s : Buffer Q Label} (hs : Reciprocal s.machine)
    (visits : List (Label × Q)) {key : Label × Q} (hkey : key ∈ visits) :
    (copySlots s visits).machine.out key = none ∧
      (copySlots s visits).machine.incoming key = none := by
  induction visits generalizing s with
  | nil => contradiction
  | cons first rest ih =>
      have hstep := copyVertex_run hs first.1 first.2
      have hr := hstep.reciprocal hs
      rcases List.mem_cons.mp hkey with rfl | hkey
      · have hempty := copyVertex_empty hs key.1 key.2
        exact ⟨(copySlots_run hr rest).out_empty hempty.1,
          (copySlots_run hr rest).in_empty hempty.2⟩
      · exact ih hr hkey

theorem copySlots_endpoints_untouched {s : Buffer Q Label} (hs : Reciprocal s.machine)
    (visits : List (Label × Q)) {e : Transition Q Label}
    (he : Stored (copySlots s visits).machine e) :
    (e.label, e.source) ∉ visits ∧ (e.label, e.target) ∉ visits := by
  constructor
  · intro h
    have hn := (copySlots_empty hs visits h).1
    have : none = some e.target := hn.symm.trans he
    contradiction
  · intro h
    have hn := (copySlots_empty hs visits h).2
    have hrec := (copySlots_run hs visits).reciprocal hs
    have : none = some e.source := hn.symm.trans ((hrec _ _ _).mp he)
    contradiction

theorem copyOut_records_le (s : Buffer Q Label) (b : Label) (v : Q) :
    (copyOut b v s).records.length ≤ s.records.length + 1 := by
  unfold copyOut
  split <;> simp

theorem copyIn_records_le (s : Buffer Q Label) (b : Label) (v : Q) :
    (copyIn b v s).records.length ≤ s.records.length + 1 := by
  unfold copyIn
  split <;> simp

theorem copyVertex_records_le (s : Buffer Q Label) (b : Label) (v : Q) :
    (copyVertex b v s).records.length ≤ s.records.length + 2 := by
  have h₁ := copyOut_records_le s b v
  have h₂ := copyIn_records_le (copyOut b v s) b v
  change (copyIn b v (copyOut b v s)).records.length ≤ _
  omega

/-- At most two copied records per visited label/root slot pair. -/
theorem copySlots_records_le (s : Buffer Q Label) (visits : List (Label × Q)) :
    (copySlots s visits).records.length ≤ s.records.length + 2 * visits.length := by
  induction visits generalizing s with
  | nil => simp [copySlots]
  | cons first rest ih =>
      have h₁ := copyVertex_records_le s first.1 first.2
      have h₂ := ih (copyVertex first.1 first.2 s)
      change (copySlots (copyVertex first.1 first.2 s) rest).records.length ≤ _
      simp only [List.length_cons]
      omega

end CompleteReachability.ClosureImplementation
