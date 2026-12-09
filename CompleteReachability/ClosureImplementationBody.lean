import CompleteReachability.ClosureImplementationPass

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

/-- The label loop of Close.  Each label completes its detach/reinsert pass
before the next label is considered; generated equalities stay pending. -/
noncomputable def labelPasses (next : Q → Q) (vertices : List Q) :
    List Label → Machine Q Label → Machine Q Label
  | [], m => m
  | b :: rest, m => labelPasses next vertices rest (labelPass next vertices b m)

theorem labelPasses_reciprocal {m : Machine Q Label} (hm : Reciprocal m)
    (next : Q → Q) (vertices : List Q) (labels : List Label) :
    Reciprocal (labelPasses next vertices labels m) := by
  induction labels generalizing m with
  | nil => exact hm
  | cons b rest ih => exact ih (labelPass_reciprocal hm next vertices b)

theorem labelPasses_images {m : Machine Q Label} (hm : Reciprocal m)
    (R : Setoid Q) (next : Q → Q) (hnext : ∀ x, R x (next x))
    (vertices : List Q) (labels : List Label) (original : Transition Q Label → Prop)
    (himages : ImageEq (pendingSetoid R m.pending) original (Stored m)) :
    ImageEq (pendingSetoid R (labelPasses next vertices labels m).pending)
      original (Stored (labelPasses next vertices labels m)) := by
  induction labels generalizing m with
  | nil => exact himages
  | cons b rest ih =>
      exact ih (labelPass_reciprocal hm next vertices b)
        (labelPass_images hm R next hnext vertices b original himages)

theorem labelPasses_sound {P : Label → Equiv.Perm Q} {S : Setoid Q}
    (hst : PermutationFold.Stable P S) {m : Machine Q Label} (hm : Reciprocal m)
    (hc : Compatible P S m) (hp : PendingSound S m.pending)
    (next : Q → Q) (hnext : ∀ x, S x (next x)) (vertices : List Q) (labels : List Label) :
    Compatible P S (labelPasses next vertices labels m) ∧
      PendingSound S (labelPasses next vertices labels m).pending := by
  induction labels generalizing m with
  | nil => exact ⟨hc, hp⟩
  | cons b rest ih =>
      have hfirst := labelPass_sound hst hm hc hp next hnext vertices b
      exact ih (labelPass_reciprocal hm next vertices b) hfirst.1 hfirst.2

variable {root : Q → Q} {pending : List (Q × Q)}

theorem labelPasses_oldRooted {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (next : Q → Q) (hnext : ∀ x, root (next x) = next x)
    (vertices : List Q) (labels : List Label) :
    Rooted root (labelPasses next vertices labels m) := by
  induction labels generalizing m with
  | nil => exact hr
  | cons b rest ih =>
      exact ih (labelPass_reciprocal hm next vertices b)
        (labelPass_oldRooted hm hr next hnext vertices b)

/-- Once a label's stored records are rooted at next, later passes preserve
that fact: copied records retain their provenance and rebasing fixes them. -/
theorem labelPasses_preserveRootedLabel {m : Machine Q Label} (hm : Reciprocal m)
    (next : Q → Q) (vertices : List Q)
    (b : Label) (hb : RootedLabel next b m) (labels : List Label) :
    RootedLabel next b (labelPasses next vertices labels m) := by
  induction labels generalizing m with
  | nil => exact hb
  | cons d rest ih =>
      apply ih (labelPass_reciprocal hm next vertices d)
      apply restoreAll_rootedLabel
      · exact fun e he hlabel => hb e (detached_stored hm vertices d he) hlabel
      · intro e he hlabel
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
        have hfixed := hb f (detached_record hm vertices d hf) hlabel
        exact ⟨congrArg next hfixed.1, congrArg next hfixed.2⟩

theorem labelPasses_visitedRooted {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (c : Components root pending)
    (hp : PendingRoots root pending)
    (labels : List Label) {b : Label} (hb : b ∈ labels) :
    RootedLabel c.next b (labelPasses c.next c.vertices labels m) := by
  induction labels generalizing m with
  | nil => contradiction
  | cons d rest ih =>
      have hm' := labelPass_reciprocal hm c.next c.vertices d
      have hr' := labelPass_oldRooted hm hr c.next c.oldRoot c.vertices d
      rcases List.mem_cons.mp hb with hbd | hb
      · subst d
        exact labelPasses_preserveRootedLabel hm' c.next c.vertices b
          (labelPass_newRooted hm hr c hp b) rest
      · exact ih hm' hr' hb

theorem labelPasses_pendingRoots {m : Machine Q Label} (hm : Reciprocal m)
    (hr : Rooted root m) (c : Components root pending)
    (hp : PendingRoots root pending)
    (hnew : PendingRoots c.next m.pending) (labels : List Label) :
    PendingRoots c.next (labelPasses c.next c.vertices labels m).pending := by
  induction labels generalizing m with
  | nil => exact hnew
  | cons b rest ih =>
      exact ih (labelPass_reciprocal hm _ _ _)
        (labelPass_oldRooted hm hr c.next c.oldRoot _ _)
        (labelPass_pendingRoots hm hr c hp hnew b)

/-- Exact number of records copied and offered to reinsertion in the label
loop.  It is evaluated on each actual intermediate table, not estimated from
the desired complexity theorem. -/
noncomputable def recordCount (next : Q → Q) (vertices : List Q) :
    List Label → Machine Q Label → ℕ
  | [], _ => 0
  | b :: rest, m => (detached m vertices b).records.length +
      recordCount next vertices rest (labelPass next vertices b m)

theorem recordCount_le (next : Q → Q) (vertices : List Q)
    (labels : List Label) (m : Machine Q Label) :
    recordCount next vertices labels m ≤ 2 * labels.length * vertices.length := by
  induction labels generalizing m with
  | nil => simp [recordCount]
  | cons b rest ih =>
      have hfirst := detached_records_le m vertices b
      have hrest := ih (labelPass next vertices b m)
      simp only [recordCount, List.length_cons]
      nlinarith

theorem labelPasses_pending_le_records (next : Q → Q) (vertices : List Q)
    (labels : List Label) {m : Machine Q Label} :
    (labelPasses next vertices labels m).pending.length ≤
      m.pending.length + recordCount next vertices labels m := by
  induction labels generalizing m with
  | nil => simp [labelPasses, recordCount]
  | cons b rest ih =>
      have hfirst := labelPass_pending_le_records next vertices b (m := m)
      have hrest := ih (m := labelPass next vertices b m)
      change (labelPasses next vertices rest (labelPass next vertices b m)).pending.length ≤ _
      simp only [recordCount]
      omega

theorem labelPasses_pending_length (next : Q → Q) (vertices : List Q)
    (labels : List Label) {m : Machine Q Label} :
    (labelPasses next vertices labels m).pending.length ≤
      m.pending.length + 2 * labels.length * vertices.length :=
  (labelPasses_pending_le_records next vertices labels).trans
    (Nat.add_le_add_left (recordCount_le next vertices labels m) _)

end CompleteReachability.ClosureImplementation
