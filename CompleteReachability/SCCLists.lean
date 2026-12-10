import CompleteReachability.SCCLasso

/-!
# Returning the popped vertex lists directly

The search wrapper stores each closing live-stack slice as a list. Its
HashSet image is exactly Lasso's snapshot-free enumeration. Hash sets in this
proof are denotations; the output routine itself stores only the slices.

The generic-driver simulation below is adapted from the Apache-2.0 licensed
Lasso `SCCEnumeration` snapshot-erasure proof. Source and license are retained
in `vendor/lasso`; the modification replaces snapshot erasure by the set
image of a returned list.
-/

namespace CompleteReachability.SCCLists

open Lasso

universe u v w
variable {State : Type u} [BEq State] [Hashable State]

/-- A proof-level denotation of a returned list. -/
def listSet (xs : List State) : Std.HashSet State :=
  xs.foldl (fun acc s => acc.insert s) (Std.HashSet.emptyWithCapacity 0)

theorem listSet_extract (live : Array State) (pos : Nat) :
    listSet (live.extract pos live.size).toList = flushedSet live pos := by
  simp only [listSet, flushedSet, Array.foldl_toList]

/-- The actual output operation appends the popped live-stack slice. -/
@[implicit_reducible] def listOps (ops : DFSOps State) (V : LowlinkView ops) : DFSOps State where
  Aux := ops.Aux × Array (List State)
  Position := ops.Position
  initAux := (ops.initAux, #[])
  getStatus := fun aux q => ops.getStatus aux.1 q
  push := fun aux q m =>
    let (base', pos) := ops.push aux.1 q m
    ((base', aux.2), pos)
  update := fun aux m d => (((ops.update aux.1 m d).1, aux.2), false)
  pop := fun succs edgeMarks aux step =>
    let lists := if V.closes aux.1 step then
      aux.2.push ((V.live aux.1).extract (V.posNat step.pos) (V.live aux.1).size).toList
      else aux.2
    (((ops.pop succs edgeMarks aux.1 step).1, lists), false)
  sccHint := fun aux => ops.sccHint aux.1
  numExplored := fun aux => ops.numExplored aux.1

/-- The denotation is used only in the refinement proof. -/
def toSets {ops : DFSOps State} {V : LowlinkView ops} (aux : (listOps ops V).Aux) :
    (enumOpsFast ops V).Aux := (aux.1, aux.2.map listSet)

theorem toSets_getStatus (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (aux : (listOps ops V).Aux) (q : State) :
    (enumOpsFast ops V).getStatus (toSets aux) q = (listOps ops V).getStatus aux q := rfl

theorem toSets_push (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (aux : (listOps ops V).Aux) (q : State) (m : Std.HashSet Nat) :
    (enumOpsFast ops V).push (toSets aux) q m =
      (toSets ((listOps ops V).push aux q m).1, ((listOps ops V).push aux q m).2) := rfl

theorem toSets_update (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (aux : (listOps ops V).Aux) (m : Std.HashSet Nat) (d : State) :
    (enumOpsFast ops V).update (toSets aux) m d =
      (toSets ((listOps ops V).update aux m d).1, ((listOps ops V).update aux m d).2) := rfl

theorem toSets_pop (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    (aux : (listOps ops V).Aux) (step : DFSStep State ops.Position) :
    (enumOpsFast ops V).pop succs edgeMarks (toSets aux) step =
      (toSets ((listOps ops V).pop succs edgeMarks aux step).1,
        ((listOps ops V).pop succs edgeMarks aux step).2) := by
  simp only [toSets, listOps, enumOpsFast]
  split <;> simp only [Array.map_push, listSet_extract]

private theorem dfsGo_toSets_of_some (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat) :
    ∀ (aux : (listOps ops V).Aux) (stack : List (DFSStep State ops.Position))
      (r : Option (State × List State) × (listOps ops V).Aux),
      dfsGo (listOps ops V) succs edgeMarks expand aux stack = some r →
      dfsGo (enumOpsFast ops V) succs edgeMarks expand (toSets aux) stack = some (r.1, toSets r.2) := by
  refine dfsGo.partial_correctness (listOps ops V) succs edgeMarks expand
    (fun aux stack r => dfsGo (enumOpsFast ops V) succs edgeMarks expand (toSets aux) stack =
      some (r.1, toSets r.2)) ?_
  intro f ih aux stack r hr
  rw [dfsGo.eq_def]
  cases stack with
  | nil =>
    simp only [Option.some.injEq] at hr
    rw [← hr]
  | cons step rest =>
    by_cases hidx : step.idx < step.succ.size
    case neg =>
      simp only [hidx, dite_false, toSets_pop] at hr ⊢
      simp only [listOps] at hr ⊢
      rcases hpop : ops.pop succs edgeMarks aux.1 step with ⟨aux'', found⟩
      simp only [hpop] at hr ⊢
      exact ih _ rest r hr
    case pos =>
      simp only [hidx, dite_true, toSets_getStatus, toSets_update, toSets_push] at hr ⊢
      simp only [listOps] at hr ⊢
      cases hgs : ops.getStatus aux.1 step.succ[step.idx] with
      | dead =>
        simp only [hgs] at hr ⊢
        exact ih _ _ r hr
      | live =>
        simp only [hgs] at hr ⊢
        exact ih _ _ r hr
      | unknown =>
        simp only [hgs] at hr ⊢
        rcases hpsh : ops.push aux.1 step.succ[step.idx] (step.succMarks[step.idx]!)
          with ⟨aux'', pos'⟩
        simp only [hpsh] at hr ⊢
        exact ih _ _ r hr

private theorem dfsGo_of_toSets_some (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat) :
    ∀ (b : (enumOpsFast ops V).Aux) (stack : List (DFSStep State ops.Position))
      (r' : Option (State × List State) × (enumOpsFast ops V).Aux),
      dfsGo (enumOpsFast ops V) succs edgeMarks expand b stack = some r' →
      ∀ aux : (listOps ops V).Aux, toSets aux = b →
        ∃ r, dfsGo (listOps ops V) succs edgeMarks expand aux stack = some r := by
  refine dfsGo.partial_correctness (enumOpsFast ops V) succs edgeMarks expand
    (fun b stack _ => ∀ aux : (listOps ops V).Aux, toSets aux = b →
      ∃ r, dfsGo (listOps ops V) succs edgeMarks expand aux stack = some r) ?_
  intro f ih b stack r' hr' aux hb
  subst hb
  rw [dfsGo.eq_def]
  cases stack with
  | nil => exact ⟨_, rfl⟩
  | cons step rest =>
    by_cases hidx : step.idx < step.succ.size
    case neg =>
      simp only [hidx, dite_false, toSets_pop] at hr' ⊢
      simp only [listOps] at hr' ⊢
      rcases hpop : ops.pop succs edgeMarks aux.1 step with ⟨aux'', found⟩
      simp only [hpop] at hr' ⊢
      exact ih _ rest r' hr' _ rfl
    case pos =>
      simp only [hidx, dite_true, toSets_getStatus, toSets_update, toSets_push] at hr' ⊢
      simp only [listOps] at hr' ⊢
      cases hgs : ops.getStatus aux.1 step.succ[step.idx] with
      | dead =>
        simp only [hgs] at hr' ⊢
        exact ih _ _ r' hr' _ rfl
      | live =>
        simp only [hgs] at hr' ⊢
        exact ih _ _ r' hr' _ rfl
      | unknown =>
        simp only [hgs] at hr' ⊢
        rcases hpsh : ops.push aux.1 step.succ[step.idx] (step.succMarks[step.idx]!)
          with ⟨aux'', pos'⟩
        simp only [hpsh] at hr' ⊢
        exact ih _ _ r' hr' _ rfl

/-- The set-denotation run steps exactly like the direct-list run. -/
theorem dfsGo_toSets (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat) (aux : (listOps ops V).Aux)
    (stack : List (DFSStep State ops.Position)) :
    dfsGo (enumOpsFast ops V) succs edgeMarks expand (toSets aux) stack =
      (dfsGo (listOps ops V) succs edgeMarks expand aux stack).map fun r => (r.1, toSets r.2) := by
  rcases h : dfsGo (listOps ops V) succs edgeMarks expand aux stack with _ | r
  · rcases h' : dfsGo (enumOpsFast ops V) succs edgeMarks expand (toSets aux) stack with _ | r'
    · rfl
    · obtain ⟨r, hr⟩ := dfsGo_of_toSets_some ops V succs edgeMarks expand _ stack r' h' aux rfl
      rw [h] at hr
      cases hr
  · exact dfsGo_toSets_of_some ops V succs edgeMarks expand aux stack r h

set_option backward.isDefEq.respectTransparency false in
theorem dfsFromRoot_toSets (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat) (aux : (listOps ops V).Aux) (q0 : State) :
    dfsFromRoot (enumOpsFast ops V) succs edgeMarks expand (toSets aux) q0 =
      ((dfsFromRoot (listOps ops V) succs edgeMarks expand aux q0).1,
        toSets (dfsFromRoot (listOps ops V) succs edgeMarks expand aux q0).2) := by
  unfold dfsFromRoot
  rw [toSets_push]
  rcases hpsh : (listOps ops V).push aux q0 (Std.HashSet.emptyWithCapacity 0) with ⟨aux', pos'⟩
  simp only
  rw [dfsGo_toSets]
  cases dfsGo (listOps ops V) succs edgeMarks expand aux' [{ state := q0, pos := pos', acc := 0, succ := (expand q0).1, succMarks := (expand q0).2.1, succOpts := (expand q0).2.2, idx := 0 }]
  <;> rfl

theorem genericDFSGo_toSets (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat) :
    ∀ (roots : List State) (aux : (listOps ops V).Aux),
      genericDFSGo (enumOpsFast ops V) succs edgeMarks expand roots (toSets aux) =
        (genericDFSGo (listOps ops V) succs edgeMarks expand roots aux).map fun r => (r.1, toSets r.2) := by
  intro roots
  induction roots with
  | nil => intro aux; rw [genericDFSGo.eq_def, genericDFSGo.eq_def]; rfl
  | cons q rest ih =>
    intro aux
    rw [genericDFSGo.eq_def, genericDFSGo.eq_def]
    simp only
    rw [toSets_getStatus]
    cases (listOps ops V).getStatus aux q with
    | dead => exact ih aux
    | live => exact ih aux
    | unknown =>
      simp only
      rw [dfsFromRoot_toSets]
      rcases hr : dfsFromRoot (listOps ops V) succs edgeMarks expand aux q with ⟨found, aux'⟩
      cases found with
      | some x => rfl
      | none => exact ih aux'

theorem genericDFS_toSets (ops : DFSOps.{u,v,w} State) (V : LowlinkView ops)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat)
    (roots : List State) (aux : (listOps ops V).Aux) :
    genericDFS (enumOpsFast ops V) succs edgeMarks expand roots (toSets aux) =
      ((genericDFS (listOps ops V) succs edgeMarks expand roots aux).1,
       toSets (genericDFS (listOps ops V) succs edgeMarks expand roots aux).2) := by
  unfold genericDFS
  rw [genericDFSGo_toSets]
  cases genericDFSGo (listOps ops V) succs edgeMarks expand roots aux <;> rfl

/-- Read the top lowlink directly.  The proof-level `tarjanView` projects the
whole lowlink column; doing that projection at every POP would be quadratic. -/
def tarjanClose (aux : TarjanAux State) (step : DFSStep State Nat) : Bool :=
  aux.dstack.back?.map Prod.fst == some step.pos

theorem tarjanClose_eq (aux : TarjanAux State) (step : DFSStep State Nat) :
    tarjanClose aux step = (tarjanView 0).closes aux step := by
  simp only [tarjanClose, LowlinkView.closes, tarjanView, Array.back?_map]
  rfl

theorem tarjanClose_fun_eq : (tarjanClose (State := State)) = (tarjanView 0).closes := by
  funext aux step
  exact tarjanClose_eq aux step

/-- The executable wrapper uses a direct top-frame read at each closing test. -/
@[implicit_reducible] def tarjanListOps : DFSOps State :=
  { listOps (tarjanOps 0) (tarjanView 0) with
    pop := fun _ _ aux step =>
      let lists := if tarjanClose aux.1 step then
        aux.2.push (aux.1.live.extract step.pos aux.1.live.size).toList
        else aux.2
      (((tarjanPop 0 aux.1 step).1, lists), false) }

theorem tarjanListOps_eq : (tarjanListOps (State := State)) =
    listOps (tarjanOps 0) (tarjanView 0) := by
  unfold tarjanListOps
  rw [tarjanClose_fun_eq]
  rfl

theorem genericDFS_tarjanListOps (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat)
    (expand : State → Array State × Array (Std.HashSet Nat) × Array Nat)
    (roots : List State) (aux : (tarjanListOps (State := State)).Aux) :
    genericDFS tarjanListOps succs edgeMarks expand roots aux =
      genericDFS (listOps (tarjanOps 0) (tarjanView 0)) succs edgeMarks expand roots aux := by
  unfold tarjanListOps
  rw [tarjanClose_fun_eq]
  rfl

/-- The concrete Tarjan result, in live-stack slice order. -/
def parts (succs : State → Array State) (vertices : List State) : List (List State) :=
  let ops := tarjanListOps
  (genericDFS ops succs (fun _ _ => ∅)
    (fun q => (succs q, (succs q).map (fun _ => ∅), #[])) vertices ops.initAux).2.2.toList

set_option backward.isDefEq.respectTransparency false in
theorem parts_sets (succs : State → Array State) (vertices : List State) :
    (parts succs vertices).map listSet = SCCLasso.sets succs vertices := by
  unfold parts SCCLasso.sets enumSCCsFast
  have hi : (enumOpsFast (tarjanOps 0) (tarjanView 0) (State := State)).initAux =
      toSets (listOps (tarjanOps 0) (tarjanView 0)).initAux := by
    simp [toSets, listOps, enumOpsFast]
  rw [hi, genericDFS_toSets]
  simp only [toSets, Array.toList_map]
  unfold tarjanListOps
  rw [tarjanClose_fun_eq]
  rfl

variable [LawfulBEq State] [LawfulHashable State]

@[simp] theorem mem_listSet (xs : List State) (q : State) :
    q ∈ listSet xs ↔ q ∈ xs := by
  have hfold : ∀ init : Std.HashSet State,
      q ∈ xs.foldl (fun acc s => acc.insert s) init ↔ q ∈ init ∨ q ∈ xs := by
    induction xs with
    | nil => intro init; simp
    | cons x rest ih =>
        intro init
        rw [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons]
        simp only [beq_iff_eq]
        tauto
  simpa [listSet] using hfold (Std.HashSet.emptyWithCapacity 0)

/-- The resource proof counts every output entry when it is retired from the
live stack.  Its bound also certifies that the physical lists have no repeats:
the set refinement already proves that they cover every vertex. -/
theorem partition_of_length [DecidableEq State] [Fintype State] [Inhabited State]
    (succs : State → Array State) (vertices : List State) (hvertices : ∀ q, q ∈ vertices)
    (hentries : (parts succs vertices).flatten.length ≤ Fintype.card State) :
    SCCIntegration.Partition (SCCLasso.graph succs) (parts succs vertices) := by
  have habstract := SCCLasso.partition succs vertices hvertices
  have hdenote : (parts succs vertices).map (fun xs => (listSet xs).toList) =
      SCCLasso.parts succs vertices := by
    simpa only [List.map_map, Function.comp_def, SCCLasso.parts] using
      congrArg (List.map Std.HashSet.toList) (parts_sets succs vertices)
  have hmember : ∀ xs ∈ parts succs vertices,
      (listSet xs).toList ∈ SCCLasso.parts succs vertices := by
    intro xs hxs
    rw [← hdenote]
    exact List.mem_map.mpr ⟨xs, hxs, rfl⟩
  have hcover : ∀ q, ∃ xs ∈ parts succs vertices, q ∈ xs := by
    intro q
    obtain ⟨ys, hys, hq⟩ := habstract.cover q
    rw [← hdenote] at hys
    obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hys
    exact ⟨xs, hxs, (mem_listSet xs q).mp (Std.HashSet.mem_toList.mp hq)⟩
  refine ⟨?_, ?_, hcover, ?_⟩
  · have hsub : (SCCLasso.parts succs vertices).flatten ⊆
        (parts succs vertices).flatten := fun q _ => List.mem_flatten.mpr (hcover q)
    have hle : (parts succs vertices).flatten.length ≤
        (SCCLasso.parts succs vertices).flatten.length := by
      simpa only [habstract.entries_eq_card] using hentries
    exact ((List.subperm_of_subset habstract.nodup hsub).perm_of_length_le hle).nodup
      habstract.nodup
  · intro xs hxs hempty
    have hn := habstract.nonempty _ (hmember xs hxs)
    apply hn
    subst xs
    simp [listSet]
  · intro xs hxs x hx y
    have hx' : x ∈ (listSet xs).toList := by simpa using hx
    have h := habstract.exact _ (hmember xs hxs) x hx' y
    simpa using h

end CompleteReachability.SCCLists
