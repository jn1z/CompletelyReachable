import CompleteReachability.ClosureImplementationComponents

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

/-- A copied transition is rebased using the parents installed by Components. -/
def rebase (root : Q → Q) (e : Transition Q Label) : Transition Q Label :=
  ⟨e.label, root e.source, root e.target⟩

def RootedLabel (root : Q → Q) (b : Label) (m : Machine Q Label) : Prop :=
  ∀ e, Stored m e → e.label = b → root e.source = e.source ∧ root e.target = e.target

theorem restore_rootedLabel {m : Machine Q Label} {root : Q → Q} {b : Label}
    (hm : RootedLabel root b m) (e : Transition Q Label)
    (he : e.label = b → root e.source = e.source ∧ root e.target = e.target) :
    RootedLabel root b (restore m e) := by
  intro f hf hb
  rcases restore_stored_origin m e f hf with hf | hfe
  · exact hm f hf hb
  · subst f
    exact he hb

theorem restoreAll_rootedLabel {m : Machine Q Label} {root : Q → Q} {b : Label}
    (hm : RootedLabel root b m) (records : List (Transition Q Label))
    (he : ∀ e ∈ records, e.label = b → root e.source = e.source ∧ root e.target = e.target) :
    RootedLabel root b (restoreAll m records) := by
  intro f hf hb
  rcases restoreAll_stored_origin m records f hf with hf | hf
  · exact hm f hf hb
  · exact he f hf hb

theorem addPair_roots {pending : List (Q × Q)} {root : Q → Q}
    (hp : PendingRoots root pending) {x y : Q} (hx : root x = x) (hy : root y = y) :
    PendingRoots root (addPair pending x y) := by
  unfold addPair
  split
  · exact hp
  · rename_i hne
    intro pair hpair
    rcases List.mem_cons.mp hpair with rfl | hpair
    · exact ⟨hx, hy, hne⟩
    · exact hp pair hpair

theorem restore_pending_roots {m : Machine Q Label} {root : Q → Q}
    (hm : Reciprocal m) (hp : PendingRoots root m.pending)
    (e : Transition Q Label) (he : root e.source = e.source ∧ root e.target = e.target)
    (hlabel : RootedLabel root e.label m) :
    PendingRoots root (restore m e).pending := by
  unfold restore
  split
  · rename_i z hz
    exact addPair_roots hp he.2 (hlabel ⟨e.label, e.source, z⟩ hz rfl).2
  · split
    · rename_i z hz
      exact addPair_roots hp he.1
        (hlabel ⟨e.label, z, e.target⟩ ((hm _ _ _).mpr hz) rfl).1
    · exact hp

theorem restoreAll_pending_roots {m : Machine Q Label} {root : Q → Q} {b : Label}
    (hm : Reciprocal m) (hp : PendingRoots root m.pending)
    (hlabel : RootedLabel root b m) (records : List (Transition Q Label))
    (he : ∀ e ∈ records, e.label = b ∧ root e.source = e.source ∧ root e.target = e.target) :
    PendingRoots root (restoreAll m records).pending := by
  induction records generalizing m with
  | nil => exact hp
  | cons e rest ih =>
      have hfirst := he e List.mem_cons_self
      have hlabel' : RootedLabel root e.label m := hfirst.1 ▸ hlabel
      have hp' := restore_pending_roots hm hp e hfirst.2 hlabel'
      exact ih (restore_reciprocal hm e) hp'
        (restore_rootedLabel hlabel e (fun _ => hfirst.2))
        (fun f hf => he f (List.mem_cons_of_mem e hf))

theorem restore_pending_length (m : Machine Q Label) (e : Transition Q Label) :
    (restore m e).pending.length ≤ m.pending.length + 1 := by
  unfold restore
  split
  · simp only [addPair]
    split <;> simp
  · split
    · simp only [addPair]
      split <;> simp
    · simp [install]

theorem restoreAll_pending_length (m : Machine Q Label) (records : List (Transition Q Label)) :
    (restoreAll m records).pending.length ≤ m.pending.length + records.length := by
  induction records generalizing m with
  | nil => simp [restoreAll]
  | cons e rest ih =>
      have hfirst := restore_pending_length m e
      have hrest := ih (restore m e)
      change (restoreAll (restore m e) rest).pending.length ≤ _
      simp only [List.length_cons]
      omega

omit [DecidableEq Q] [DecidableEq Label] in
theorem rebase_images (R : Setoid Q) (root : Q → Q) (hroot : ∀ x, R x (root x))
    (m : Machine Q Label) (records : List (Transition Q Label)) :
    ImageEq R (fun e => Stored m e ∨ e ∈ records)
      (fun e => Stored m e ∨ e ∈ records.map (rebase root)) := by
  constructor
  · intro e he
    rcases he with he | he
    · exact ⟨e, Or.inl he, rfl, R.refl _, R.refl _⟩
    · exact ⟨rebase root e, Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩),
        rfl, hroot e.source, hroot e.target⟩
  · intro e he
    rcases he with he | he
    · exact ⟨e, Or.inl he, rfl, R.refl _, R.refl _⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact ⟨f, Or.inr hf, rfl, R.symm (hroot f.source), R.symm (hroot f.target)⟩

theorem copyOut_record_labels {s : Buffer Q Label} {b : Label}
    (h : ∀ e ∈ s.records, e.label = b) (v : Q) :
    ∀ e ∈ (copyOut b v s).records, e.label = b := by
  unfold copyOut
  split
  · exact h
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact h e he

theorem copyIn_record_labels {s : Buffer Q Label} {b : Label}
    (h : ∀ e ∈ s.records, e.label = b) (v : Q) :
    ∀ e ∈ (copyIn b v s).records, e.label = b := by
  unfold copyIn
  split
  · exact h
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact h e he

theorem copySlots_record_labels {s : Buffer Q Label} {b : Label}
    (h : ∀ e ∈ s.records, e.label = b) (vertices : List Q) :
    ∀ e ∈ (copySlots s (vertices.map (fun v => (b, v)))).records, e.label = b := by
  induction vertices generalizing s with
  | nil => exact h
  | cons v vs ih =>
      exact ih (copyIn_record_labels (copyOut_record_labels h v) v)

variable {root : Q → Q} {pending : List (Q × Q)}

noncomputable def detached (m : Machine Q Label) (vertices : List Q) (b : Label) :
    Buffer Q Label := copySlots ⟨m, []⟩ (vertices.map (fun v => (b, v)))

noncomputable def labelPass (next : Q → Q) (vertices : List Q) (b : Label)
    (m : Machine Q Label) : Machine Q Label :=
  let d := detached m vertices b
  restoreAll d.machine (d.records.map (rebase next))

theorem detached_run {m : Machine Q Label} (hm : Reciprocal m)
    (vertices : List Q) (b : Label) : DetachRun ⟨m, []⟩ (detached m vertices b) :=
  copySlots_run hm _

theorem detached_stored {m : Machine Q Label} (hm : Reciprocal m)
    (vertices : List Q) (b : Label) {e : Transition Q Label}
    (he : Stored (detached m vertices b).machine e) : Stored m e := by
  have h := ((detached_run hm vertices b).transitions e).mpr (Or.inl he)
  simpa using h

theorem detached_record {m : Machine Q Label} (hm : Reciprocal m)
    (vertices : List Q) (b : Label) {e : Transition Q Label}
    (he : e ∈ (detached m vertices b).records) : Stored m e := by
  have h := ((detached_run hm vertices b).transitions e).mpr (Or.inr he)
  simpa using h

theorem detached_labels (m : Machine Q Label) (vertices : List Q) (b : Label) :
    ∀ e ∈ (detached m vertices b).records, e.label = b :=
  copySlots_record_labels (by simp) _

theorem labelPass_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (next : Q → Q) (vertices : List Q) (b : Label) :
    Reciprocal (labelPass next vertices b m) :=
  restoreAll_reciprocal ((detached_run hm vertices b).reciprocal hm) _

theorem labelPass_images {m : Machine Q Label} (hm : Reciprocal m)
    (R : Setoid Q) (next : Q → Q) (hnext : ∀ x, R x (next x))
    (vertices : List Q) (b : Label) (original : Transition Q Label → Prop)
    (himages : ImageEq (pendingSetoid R m.pending) original (Stored m)) :
    ImageEq (pendingSetoid R (labelPass next vertices b m).pending)
      original (Stored (labelPass next vertices b m)) := by
  let d := detached m vertices b
  have hd := detached_run hm vertices b
  have hcon : ImageEq (pendingSetoid R m.pending) (Stored m)
      (fun e => Stored d.machine e ∨ e ∈ d.records) := by
    exact imageEq_of_iff _ (fun e => by simpa using (hd.transitions e))
  have hreb := rebase_images (pendingSetoid R m.pending) next
    (fun x => le_pendingSetoid _ _ (hnext x)) d.machine d.records
  apply restoreAll_images (hd.reciprocal hm) R original
  simpa only [hd.pending_eq] using (himages.trans hcon).trans hreb

theorem labelPass_sound {P : Label → Equiv.Perm Q} {S : Setoid Q}
    (hst : PermutationFold.Stable P S) {m : Machine Q Label} (hm : Reciprocal m)
    (hc : Compatible P S m) (hp : PendingSound S m.pending)
    (next : Q → Q) (hnext : ∀ x, S x (next x)) (vertices : List Q) (b : Label) :
    Compatible P S (labelPass next vertices b m) ∧
      PendingSound S (labelPass next vertices b m).pending := by
  have hd := detached_run hm vertices b
  apply restoreAll_sound hst (hd.reciprocal hm)
  · exact fun e he => hc e (detached_stored hm vertices b he)
  · simpa only [hd.pending_eq] using hp
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact S.trans (S.symm ((hst _ _ _).mp (hnext f.source)))
      (S.trans (hc f (detached_record hm vertices b hf)) (hnext f.target))

theorem labelPass_oldRooted {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (next : Q → Q) (hnext : ∀ x, root (next x) = next x)
    (vertices : List Q) (b : Label) : Rooted root (labelPass next vertices b m) := by
  apply restoreAll_rooted
  · exact fun e he => hr e (detached_stored hm vertices b he)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨hnext f.source, hnext f.target⟩

theorem labelPass_otherRooted {m : Machine Q Label} (hm : Reciprocal m)
    {next : Q → Q} {b d : Label} (hne : d ≠ b) (hr : RootedLabel next d m)
    (vertices : List Q) : RootedLabel next d (labelPass next vertices b m) := by
  apply restoreAll_rootedLabel
  · exact fun e he hb => hr e (detached_stored hm vertices b he) hb
  · intro e he hed
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hfb := detached_labels m vertices b f hf
    exact False.elim (hne (hed.symm.trans hfb))

theorem detached_newRooted {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (c : Components root pending)
    (hp : PendingRoots root pending) (b : Label) :
    RootedLabel c.next b (detached m c.vertices b).machine := by
  intro e he heb
  have hold := hr e (detached_stored hm c.vertices b he)
  have hnot := copySlots_endpoints_untouched hm
    (c.vertices.map (fun v => (b, v))) he
  have hs : e.source ∉ active pending := by
    intro h
    apply hnot.1
    simp [heb, (c.mem_vertices _).mpr h]
  have ht : e.target ∉ active pending := by
    intro h
    apply hnot.2
    simp [heb, (c.mem_vertices _).mpr h]
  exact ⟨c.inactive_fixed hp hold.1 hs, c.inactive_fixed hp hold.2 ht⟩

theorem labelPass_newRooted {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (c : Components root pending)
    (hp : PendingRoots root pending) (b : Label) :
    RootedLabel c.next b (labelPass c.next c.vertices b m) := by
  apply restoreAll_rootedLabel (detached_newRooted hm hr c hp b)
  intro e he _
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact ⟨c.idempotent f.source, c.idempotent f.target⟩

theorem labelPass_pendingRoots {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (c : Components root pending)
    (hp : PendingRoots root pending)
    (hnew : PendingRoots c.next m.pending) (b : Label) :
    PendingRoots c.next (labelPass c.next c.vertices b m).pending := by
  have hd := detached_run hm c.vertices b
  apply restoreAll_pending_roots (hd.reciprocal hm)
  · simpa only [hd.pending_eq] using hnew
  · exact detached_newRooted hm hr c hp b
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨detached_labels m c.vertices b f hf,
      c.idempotent f.source, c.idempotent f.target⟩

theorem detached_records_le (m : Machine Q Label) (vertices : List Q) (b : Label) :
    (detached m vertices b).records.length ≤ 2 * vertices.length := by
  simpa [detached] using copySlots_records_le (⟨m, []⟩ : Buffer Q Label)
    (vertices.map (fun v => (b, v)))

/-- Each restored record produces at most one pending equality. -/
theorem labelPass_pending_le_records (next : Q → Q) (vertices : List Q) (b : Label)
    {m : Machine Q Label} :
    (labelPass next vertices b m).pending.length ≤
      m.pending.length + (detached m vertices b).records.length := by
  have hrest := restoreAll_pending_length (detached m vertices b).machine
    ((detached m vertices b).records.map (rebase next))
  simpa only [labelPass, List.length_map, detached, copySlots_pending_eq] using hrest

theorem labelPass_pending_length (next : Q → Q) (vertices : List Q) (b : Label)
    {m : Machine Q Label} :
    (labelPass next vertices b m).pending.length ≤ m.pending.length + 2 * vertices.length :=
  (labelPass_pending_le_records next vertices b).trans
    (Nat.add_le_add_left (detached_records_le m vertices b) _)

end CompleteReachability.ClosureImplementation
