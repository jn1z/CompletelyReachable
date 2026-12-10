import CompleteReachability.SCCLists
import CompleteReachability.SCCTraversalRun
import CompleteReachability.SCCMemory
import CompleteReachability.SCCMasks

/-!
# Resource bounds for the concrete Tarjan refinement

The counters are supplied by the branch trace of the actual DFS driver.
The closing-POP work is the number of entries removed by `liveFlush`;
the output slice has exactly that length.  The live-stack identity pays
for all such removals by preceding PUSH operations.  Indexed table access
has the representation proved in `SCCMemory`, so no hashing bound is used.
-/

namespace CompleteReachability.SCCResources

open Lasso SCCTraversal

universe u
variable {Q : Type u} [BEq Q] [Hashable Q]

abbrev ops : DFSOps Q := SCCLists.tarjanListOps

def expand (succs : Q → Array Q) (q : Q) :
    Array Q × Array (Std.HashSet Nat) × Array Nat :=
  (succs q, (succs q).map (fun _ => ∅), #[])

def liveSize (aux : (ops (Q := Q)).Aux) : Nat := aux.1.live.size

def retired (aux : (ops (Q := Q)).Aux) (frame : DFSStep Q Nat) : Nat :=
  aux.1.live.size - (tarjanPop 0 aux.1 frame).1.live.size

def outputSlice (aux : (ops (Q := Q)).Aux) (frame : DFSStep Q Nat) : Array Q :=
  if (tarjanView 0).closes aux.1 frame then aux.1.live.extract frame.pos aux.1.live.size
  else #[]

theorem liveFlush_size_eq (live : Array Q) (index : Std.HashMap Q Nat)
    (dead : Std.HashSet Q) (position : Nat) :
    (liveFlush live index dead position).1.size = min position live.size := by
  by_cases h : position ≤ live.size
  · rw [liveFlush_size position live index dead h, Nat.min_eq_left h]
  · have hn : ¬ live.size > position := by omega
    rw [liveFlush, ite_eq_right hn, Nat.min_eq_right (by omega)]

theorem pop_live_le (aux : TarjanAux Q) (frame : DFSStep Q Nat) :
    (tarjanPop 0 aux frame).1.live.size ≤ aux.live.size := by
  cases hb : aux.dstack.back? with
  | none => simp [tarjanPop, hb]
  | some pair =>
      rcases pair with ⟨low, acc⟩
      by_cases hl : low = frame.pos
      · simp only [tarjanPop, hb, ite_eq_left hl]
        split <;> simp [liveFlush_size_eq]
      · cases hp : aux.dstack.pop.back? with
        | none => simp [tarjanPop, hb, hl, hp]
        | some pair => rcases pair with ⟨low', acc'⟩; simp [tarjanPop, hb, hl, hp]

theorem outputSlice_size (aux : (ops (Q := Q)).Aux) (frame : DFSStep Q Nat) :
    (outputSlice aux frame).size = retired aux frame := by
  cases hb : aux.1.dstack.back? with
  | none => simp [outputSlice, retired, LowlinkView.closes, tarjanView, tarjanPop,
      Array.back?_map, hb]
  | some pair =>
      rcases pair with ⟨low, acc⟩
      by_cases hl : low = frame.pos
      · have hslice : (aux.1.live.extract frame.pos aux.1.live.size).size =
            aux.1.live.size - min frame.pos aux.1.live.size := by
          simp only [Array.size_extract]
          omega
        have hc : (tarjanView 0).closes aux.1 frame = true := by
          simp [LowlinkView.closes, tarjanView, Array.back?_map, hb, hl]
        simp only [outputSlice, hc, ite_true, retired, tarjanPop, hb, ite_eq_left hl]
        split <;> simp [liveFlush_size_eq, hslice]
      · cases hp : aux.1.dstack.pop.back? with
        | none => simp [outputSlice, retired, LowlinkView.closes, tarjanView, tarjanPop,
            Array.back?_map, hb, hl, hp]
        | some pair =>
            rcases pair with ⟨low', acc'⟩
            simp [outputSlice, retired, LowlinkView.closes, tarjanView, tarjanPop,
              Array.back?_map, hb, hl, hp]

theorem liveSize_push (aux : (ops (Q := Q)).Aux) (q : Q) (marks : Std.HashSet Nat) :
    liveSize (ops.push aux q marks).1 = liveSize aux + 1 := by
  simp [liveSize, SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps, tarjanPush]

theorem liveSize_update (aux : (ops (Q := Q)).Aux) (marks : Std.HashSet Nat) (q : Q) :
    liveSize (ops.update aux marks q).1 = liveSize aux := by
  cases hb : aux.1.dstack.back? with
  | none => simp [liveSize, SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps, tarjanUpdate, hb]
  | some pair =>
      rcases pair with ⟨low, acc⟩
      simp [liveSize, SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps, tarjanUpdate, hb]

theorem liveSize_pop (succs : Q → Array Q) (edgeMarks : Q → Q → Std.HashSet Nat)
    (aux : (ops (Q := Q)).Aux) (frame : DFSStep Q Nat) :
    liveSize (ops.pop succs edgeMarks aux frame).1 + retired aux frame = liveSize aux := by
  change (tarjanPop 0 aux.1 frame).1.live.size +
    (aux.1.live.size - (tarjanPop 0 aux.1 frame).1.live.size) = aux.1.live.size
  exact Nat.add_sub_of_le (pop_live_le aux.1 frame)

def outputEntries (aux : (ops (Q := Q)).Aux) : Nat := aux.2.toList.flatten.length

theorem outputEntries_push (aux : (ops (Q := Q)).Aux) (q : Q)
    (marks : Std.HashSet Nat) :
    outputEntries (ops.push aux q marks).1 = outputEntries aux := rfl

theorem outputEntries_update (aux : (ops (Q := Q)).Aux) (marks : Std.HashSet Nat)
    (q : Q) : outputEntries (ops.update aux marks q).1 = outputEntries aux := rfl

theorem outputEntries_pop (succs : Q → Array Q)
    (edgeMarks : Q → Q → Std.HashSet Nat) (aux : (ops (Q := Q)).Aux)
    (frame : DFSStep Q Nat) :
    outputEntries (ops.pop succs edgeMarks aux frame).1 =
      outputEntries aux + retired aux frame := by
  rw [← outputSlice_size]
  simp only [outputEntries, SCCLists.tarjanListOps, SCCLists.tarjanClose_eq, outputSlice]
  split <;> simp [tarjanView]

theorem step_outputEntries {succs : Q → Array Q}
    {a b : Config (ops (Q := Q))} {work : Work}
    (h : Step ops succs (fun _ _ => ∅) (expand succs) retired a b work) :
    outputEntries b.aux = outputEntries a.aux + work.flushed := by
  cases h with
  | rootSkip => rfl
  | rootEnter => rfl
  | dead => rfl
  | live => rfl
  | enter => rfl
  | leave aux _ frame _ _ _ => exact outputEntries_pop succs (fun _ _ => ∅) aux frame

/-- Every output entry is copied by exactly one retirement iteration. -/
theorem trace_outputEntries {succs : Q → Array Q}
    {a b : Config (ops (Q := Q))} {work : Work}
    (h : Trace ops succs (fun _ _ => ∅) (expand succs) retired a b work) :
    outputEntries b.aux = outputEntries a.aux + work.flushed := by
  induction h with
  | refl => rfl
  | @step a mid b x y head tail ih =>
      have hh := step_outputEntries head
      change outputEntries b.aux = outputEntries a.aux + (x.flushed + y.flushed)
      omega

/-- The general driver's mark-processing loops are empty in every prefix
of this SCC specialization, and its accumulators fit in one bit. -/
theorem prefix_mark_invariant {succs : Q → Array Q} {roots : List Q}
    {final : Config (ops (Q := Q))} {work : Work}
    (h : Trace ops succs (fun _ _ => ∅) (expand succs) retired
      ⟨ops.initAux, roots, []⟩ final work) :
    SCCMasks.StackEmpty final.stack ∧ SCCMasks.Bits final.aux.1.dstack :=
  SCCMasks.prefix_invariant h

variable [Inhabited Q] [LawfulBEq Q] [LawfulHashable Q]

/-- Dropping proof snapshots does not change any callback's status laws. -/
def lawful : LawfulDFSOps (ops (Q := Q)) where
  WellFormed := fun aux => (tarjanLawful 0).WellFormed aux.1
  wf_push := fun aux q marks h hw => (tarjanLawful 0).wf_push aux.1 q marks h hw
  wf_update := fun aux marks q hw => (tarjanLawful 0).wf_update aux.1 marks q hw
  wf_pop := fun succs edgeMarks aux frame hw => (tarjanLawful 0).wf_pop succs edgeMarks aux.1 frame hw
  push_status := fun aux q marks q' => (tarjanLawful 0).push_status aux.1 q marks q'
  update_status := fun aux marks q q' => (tarjanLawful 0).update_status aux.1 marks q q'
  pop_status := fun succs edgeMarks aux frame q hw =>
    (tarjanLawful 0).pop_status succs edgeMarks aux.1 frame q hw

theorem initial_wellFormed : (lawful (Q := Q)).WellFormed ops.initAux := liveWF_init 0

omit [Inhabited Q] [LawfulBEq Q] [LawfulHashable Q] in
theorem initial_unknown (q : Q) : (ops (Q := Q)).getStatus ops.initAux q = .unknown := by
  simp [SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps, tarjanInitAux, tarjanGetStatus]

def finalState (succs : Q → Array Q) (vertices : List Q) : (ops (Q := Q)).Aux :=
  (genericDFS ops succs (fun _ _ => ∅) (expand succs) vertices ops.initAux).2

omit [Inhabited Q] [LawfulBEq Q] [LawfulHashable Q] in
/-- Enumeration continues after every component, including the first one. -/
theorem never_reports (succs : Q → Array Q) (vertices : List Q) :
    (genericDFS ops succs (fun _ _ => ∅) (expand succs) vertices ops.initAux).1 = none := by
  have hfast :
      (genericDFS (enumOpsFast (tarjanOps 0) (tarjanView 0)) succs
        (fun _ _ => ∅) (expand succs) vertices
        (enumOpsFast (tarjanOps 0) (tarjanView 0)).initAux).1 = none := by
    have hi : (enumOpsFast (tarjanOps 0) (tarjanView 0) (State := Q)).initAux =
        forgetSnapshots (enumOps (tarjanOps 0) (tarjanView 0)).initAux := by
      simp [enumOpsFast, enumOps, forgetSnapshots]
    have hn := enumOps_never_reports (tarjanOps (State := Q) 0) (tarjanView 0)
      succs (fun _ _ => ∅) (expand succs) vertices
    unfold genericDFS at hn ⊢
    rw [hi, genericDFSGo_enumOpsFast]
    cases hr : genericDFSGo (enumOps (tarjanOps 0) (tarjanView 0)) succs
      (fun _ _ => ∅) (expand succs) vertices (enumOps (tarjanOps 0) (tarjanView 0)).initAux
      <;> simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  have hi : (enumOpsFast (tarjanOps 0) (tarjanView 0) (State := Q)).initAux =
      SCCLists.toSets (SCCLists.listOps (tarjanOps (State := Q) 0) (tarjanView 0)).initAux := by
    simp [SCCLists.toSets, SCCLists.listOps, enumOpsFast]
  rw [hi, SCCLists.genericDFS_toSets] at hfast
  rw [SCCLists.genericDFS_tarjanListOps]
  exact hfast

/-- The resource trace ends at the state computed by the concrete driver. -/
theorem run_trace (succs : Q → Array Q) (vertices : List Q)
    (cover : ∀ q, q ∈ vertices) :
    ∃ work, Trace ops succs (fun _ _ => ∅) (expand succs) retired
      ⟨ops.initAux, vertices, []⟩ ⟨finalState succs vertices, [], []⟩ work := by
  apply genericDFS_trace ops succs (fun _ _ => ∅) (expand succs) retired lawful
    (initialStates := vertices) (fr := ⟨vertices, fun q _ => cover q⟩)
    (hwf := initial_wellFormed) (hnone := never_reports succs vertices)
  exact fun _ => rfl

variable [Fintype Q]

/-- Bounds for any execution prefix, including its live stack and all output
slice entries allocated so far. -/
theorem prefix_bounds (succs : Q → Array Q) {roots : List Q}
    {final : Config (ops (Q := Q))} {work : Work}
    (h : Trace ops succs (fun _ _ => ∅) (expand succs) retired
      ⟨ops.initAux, roots, []⟩ final work) :
    work.driver ≤ roots.length + Fintype.card Q + edgeCount (expand succs) ∧
    work.pushes ≤ Fintype.card Q ∧ work.expanded ≤ edgeCount (expand succs) ∧
    work.flushed ≤ Fintype.card Q ∧ liveSize final.aux ≤ Fintype.card Q ∧
    final.stack.length ≤ roots.length + Fintype.card Q + edgeCount (expand succs) := by
  obtain ⟨hd, hp, he, hs⟩ := h.bounds lawful initial_wellFormed initial_unknown
  have hf := h.retirements lawful liveSize liveSize_push liveSize_update
    (liveSize_pop succs (fun _ _ => ∅))
  change work.flushed + liveSize final.aux = 0 + work.pushes at hf
  omega


/-- The direct-list implementation returns at most one output entry per
vertex. Together with coverage this also proves that no vertex is repeated. -/
theorem parts_entries_le (succs : Q → Array Q) (vertices : List Q)
    (cover : ∀ q, q ∈ vertices) :
    (SCCLists.parts succs vertices).flatten.length ≤ Fintype.card Q := by
  obtain ⟨work, h⟩ := run_trace succs vertices cover
  have hc := trace_outputEntries h
  have hf := (prefix_bounds succs h).2.2.2.1
  change (SCCLists.parts succs vertices).flatten.length = 0 + work.flushed at hc
  omega

/-- A conservative instruction inventory: initialization, driver dispatch,
PUSH, cached successor entries, and retirement/output-copy iterations.
All four latter terms are counts from the actual branch trace. -/
def time (vertices : Nat) (work : Work) : Nat :=
  16 * vertices + 64 * work.driver + 32 * work.pushes +
    8 * work.expanded + 32 * work.flushed

/-- A conservative allocation inventory.  It permits retaining every fixed
size driver frame ever made, and every output/adjacency-copy node.  Thus it
also bounds maximum live workspace without a garbage-collection assumption. -/
def words (vertices : Nat) (work : Work) : Nat :=
  16 * vertices + 16 * work.driver + 8 * work.pushes +
    4 * work.expanded + 8 * work.flushed

theorem resources (succs : Q → Array Q) {roots : List Q}
    (hroots : roots.length = Fintype.card Q)
    {final : Config (ops (Q := Q))} {work : Work}
    (h : Trace ops succs (fun _ _ => ∅) (expand succs) retired
      ⟨ops.initAux, roots, []⟩ final work) :
    time (Fintype.card Q) work ≤ 208 * (Fintype.card Q + edgeCount (expand succs)) ∧
    words (Fintype.card Q) work ≤ 64 * (Fintype.card Q + edgeCount (expand succs)) := by
  obtain ⟨hd, hp, he, hf, _, _⟩ := prefix_bounds succs h
  rw [hroots] at hd
  simp only [time, words]
  omega

end CompleteReachability.SCCResources
