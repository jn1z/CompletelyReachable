import CompleteReachability.SCCLists
import CompleteReachability.SCCTraversal

/-!
# Constant-sized mark processing in the SCC specialization

The general Lasso driver supports sets of acceptance marks.  This SCC run
supplies empty sets.  The following invariant follows the actual traversal:
every cached mark is empty, each incoming-edge accumulator is zero, and each
Tarjan accumulator occupies only the internal-edge bit.  Thus no mark-set
fold hides uncounted iteration work in the SCC specialization.
-/

namespace CompleteReachability.SCCMasks

open Lasso SCCTraversal

universe u v w
variable {Q : Type u}

def expand (succs : Q → Array Q) (q : Q) :
    Array Q × Array (Std.HashSet Nat) × Array Nat :=
  (succs q, (succs q).map (fun _ => ∅), #[])

def FrameEmpty {P : Type w} (frame : DFSStep Q P) : Prop :=
  frame.acc = 0 ∧ frame.succMarks = frame.succ.map (fun _ => ∅) ∧ frame.succOpts = #[]

def StackEmpty {P : Type w} (stack : List (DFSStep Q P)) : Prop :=
  ∀ frame ∈ stack, FrameEmpty frame

theorem empty_bitmask : marksToBitmask (∅ : Std.HashSet Nat) = 0 := by
  simp [marksToBitmask]

theorem root_empty : rootMarks.toList.length = 0 ∧ marksToBitmask rootMarks = 0 := by
  simp [rootMarks, marksToBitmask]

theorem FrameEmpty.cached {P : Type w} {frame : DFSStep Q P}
    (h : FrameEmpty frame) (hi : frame.idx < frame.succ.size) :
    frame.succMarks[frame.idx]! = ∅ :=
  DFSStep.succMarks_get (edgeMarks := fun _ _ => ∅) h.2.1 hi

/-- The actual list consumed by each acceptance-mark fold has zero entries. -/
theorem FrameEmpty.fold_work {P : Type w} {frame : DFSStep Q P}
    (h : FrameEmpty frame) (hi : frame.idx < frame.succ.size) :
    frame.succMarks[frame.idx]!.toList.length = 0 ∧
      marksToBitmask frame.succMarks[frame.idx]! = 0 := by
  rw [h.cached hi]
  simp [empty_bitmask]

theorem FrameEmpty.bump {P : Type w} {frame : DFSStep Q P}
    (h : FrameEmpty frame) : FrameEmpty { frame with idx := frame.idx + 1 } := h

theorem newFrame_empty (succs : Q → Array Q) (q : Q) {P : Type w} (pos : P) :
    FrameEmpty (newFrame (expand succs) q pos 0) := ⟨rfl, rfl, rfl⟩

variable [BEq Q] [Hashable Q]
variable {ops : DFSOps.{u,v,w} Q} {succs : Q → Array Q}
variable {edgeMarks : Q → Q → Std.HashSet Nat}
variable {retired : ops.Aux → DFSStep Q ops.Position → Nat}

theorem step_stack {a b : Config ops} {work : Work}
    (h : Step ops succs edgeMarks (expand succs) retired a b work)
    (ha : StackEmpty a.stack) : StackEmpty b.stack := by
  cases h with
  | rootSkip => intro f hf; simp at hf
  | rootEnter aux q roots fresh =>
      intro f hf
      rcases List.mem_singleton.mp hf with rfl
      exact newFrame_empty _ _ _
  | dead aux roots frame rest pending dead =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact (ha frame (by simp)).bump
      · exact ha f (by simp [hf])
  | live aux roots frame rest pending live continues =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact (ha frame (by simp)).bump
      · exact ha f (by simp [hf])
  | enter aux roots frame rest pending fresh =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [(ha frame (by simp)).cached pending, empty_bitmask]
        exact newFrame_empty _ _ _
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact (ha frame (by simp)).bump
        · exact ha f (by simp [hf])
  | leave aux roots frame rest exhausted continues =>
      intro f hf
      exact ha f (by simp [hf])

theorem trace_stack {a b : Config ops} {work : Work}
    (h : Trace ops succs edgeMarks (expand succs) retired a b work)
    (ha : StackEmpty a.stack) : StackEmpty b.stack := by
  induction h with
  | refl => exact ha
  | step head tail ih => exact ih (step_stack head ha)

/-- This includes arbitrary prefixes, while marks are still cached in frames. -/
theorem prefix_stack {roots : List Q} {b : Config ops} {work : Work}
    (h : Trace ops succs edgeMarks (expand succs) retired
      ⟨ops.initAux, roots, []⟩ b work) : StackEmpty b.stack :=
  trace_stack h (by intro f hf; simp at hf)

def Bits (stack : Array (Nat × Nat)) : Prop := ∀ entry ∈ stack, entry.2 ≤ 1

theorem Bits.pop {stack : Array (Nat × Nat)} (h : Bits stack) : Bits stack.pop := by
  intro entry he
  have hm : entry ∈ stack.pop.toList := Array.mem_toList_iff.mpr he
  rw [Array.toList_pop] at hm
  exact h entry (Array.mem_toList_iff.mp (List.dropLast_subset stack.toList hm))

theorem Bits.push {stack : Array (Nat × Nat)} (h : Bits stack)
    (position value : Nat) (hv : value ≤ 1) : Bits (stack.push (position, value)) := by
  intro entry he
  rcases Array.mem_push.mp he with he | rfl
  · exact h entry he
  · exact hv

theorem Bits.back {stack : Array (Nat × Nat)} (h : Bits stack) {low acc : Nat}
    (hb : stack.back? = some (low, acc)) : acc ≤ 1 :=
  h _ (Array.mem_of_back? hb)

theorem or_bit {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b ≤ 1 := by
  have h := Nat.or_lt_two_pow (n := 1) (x := a) (y := b) (by omega) (by omega)
  exact Nat.le_of_lt_succ h

theorem push_bits (aux : TarjanAux Q) (q : Q) (marks : Std.HashSet Nat)
    (h : Bits aux.dstack) : Bits (tarjanPush aux q marks).1.dstack :=
  h.push aux.live.size 0 (by decide)

theorem update_bits (aux : TarjanAux Q) (q : Q) (marks : Std.HashSet Nat)
    (hm : marks = ∅) (h : Bits aux.dstack) :
    Bits (tarjanUpdate 0 aux marks q).1.dstack := by
  cases hb : aux.dstack.back? with
  | none => simpa [tarjanUpdate, hb] using h
  | some pair =>
      rcases pair with ⟨low, acc⟩
      simpa [tarjanUpdate, hb, hm, empty_bitmask] using
        h.pop.push (min low (aux.liveIndex.getD q 0)) (acc ||| 1)
          (or_bit (h.back hb) (by decide))

theorem pop_bits (aux : TarjanAux Q) (frame : DFSStep Q Nat)
    (hf : frame.acc = 0) (h : Bits aux.dstack) :
    Bits (tarjanPop 0 aux frame).1.dstack := by
  cases hb : aux.dstack.back? with
  | none => simpa [tarjanPop, hb] using h
  | some pair =>
      rcases pair with ⟨low, acc⟩
      by_cases hc : low = frame.pos
      · simp only [tarjanPop, hb, ite_eq_left hc]
        split <;> exact h.pop
      · cases hp : aux.dstack.pop.back? with
        | none => simpa [tarjanPop, hb, hc, hp] using h.pop
        | some pair =>
            rcases pair with ⟨low', acc'⟩
            simpa [tarjanPop, hb, hc, hp, hf] using
              h.pop.pop.push (min low' low) (acc' ||| acc ||| 1)
                (or_bit (or_bit (h.pop.back hp) (h.back hb)) (by decide))

abbrev tarjanOps : DFSOps Q := SCCLists.tarjanListOps

theorem step_bits {a b : Config (tarjanOps (Q := Q))} {work : Work}
    {retired : (tarjanOps (Q := Q)).Aux → DFSStep Q Nat → Nat}
    (h : Step tarjanOps succs edgeMarks (expand succs) retired a b work)
    (hs : StackEmpty a.stack) (ha : Bits a.aux.1.dstack) : Bits b.aux.1.dstack := by
  cases h with
  | rootSkip => exact ha
  | rootEnter aux q roots fresh => exact push_bits aux.1 q rootMarks ha
  | dead => exact ha
  | live aux roots frame rest pending live continues =>
      exact update_bits _ _ _ ((hs frame (by simp)).cached pending) ha
  | enter aux roots frame rest pending fresh =>
      exact push_bits aux.1 frame.succ[frame.idx] frame.succMarks[frame.idx]! ha
  | leave aux roots frame rest exhausted continues =>
      exact pop_bits _ _ (hs frame (by simp)).1 ha

theorem trace_bits {a b : Config (tarjanOps (Q := Q))} {work : Work}
    {retired : (tarjanOps (Q := Q)).Aux → DFSStep Q Nat → Nat}
    (h : Trace tarjanOps succs edgeMarks (expand succs) retired a b work)
    (hs : StackEmpty a.stack) (ha : Bits a.aux.1.dstack) : Bits b.aux.1.dstack := by
  induction h with
  | refl => exact ha
  | step head tail ih => exact ih (step_stack head hs) (step_bits head hs ha)

/-- Both cache and one-bit accumulator facts hold on the counted run. -/
theorem prefix_invariant {roots : List Q} {b : Config (tarjanOps (Q := Q))} {work : Work}
    {retired : (tarjanOps (Q := Q)).Aux → DFSStep Q Nat → Nat}
    (h : Trace tarjanOps succs edgeMarks (expand succs) retired
      ⟨tarjanOps.initAux, roots, []⟩ b work) :
    StackEmpty b.stack ∧ Bits b.aux.1.dstack := by
  refine ⟨prefix_stack h, trace_bits h (by intro f hf; simp at hf) ?_⟩
  intro entry he
  simp [SCCLists.tarjanListOps, SCCLists.listOps, Lasso.tarjanOps,
    tarjanInitAux] at he

end CompleteReachability.SCCMasks
