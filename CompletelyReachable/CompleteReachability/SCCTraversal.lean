import Lasso.SCC.GenericDFS
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

/-!
# Counted transitions of the SCC depth-first search

These transitions are the branches of `Lasso.genericDFSGo` and `Lasso.dfsGo`.
They count root tests, successor dispatches, backtracks, fresh frames, cached
successor entries, and entries retired by the refinement's POP operation.
The count is attached to the branch that performs the operation.

For finite indexed states, the potential is the number of remaining roots,
plus one unit and the outgoing degree of every unknown state, plus the live
DFS frame count and the number of unconsumed successors in those frames.
Every driver transition decreases this potential by exactly one.  This gives
the linear driver bound for every execution prefix, including early prefixes.
-/

namespace CompleteReachability.SCCTraversal

open Lasso

universe u v w

structure Work where
  driver : ℕ
  pushes : ℕ
  expanded : ℕ
  flushed : ℕ

instance : Zero Work := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add Work := ⟨fun a b =>
  ⟨a.driver + b.driver, a.pushes + b.pushes,
   a.expanded + b.expanded, a.flushed + b.flushed⟩⟩

@[simp] theorem Work.zero_add (a : Work) : 0 + a = a := by
  change Work.mk (0 + a.driver) (0 + a.pushes) (0 + a.expanded) (0 + a.flushed) = a
  simp only [Nat.zero_add]

@[simp] theorem Work.add_zero (a : Work) : a + 0 = a := by
  cases a
  rfl

theorem Work.add_assoc (a b c : Work) : (a + b) + c = a + (b + c) := by
  change Work.mk ((a.driver + b.driver) + c.driver) ((a.pushes + b.pushes) + c.pushes)
    ((a.expanded + b.expanded) + c.expanded) ((a.flushed + b.flushed) + c.flushed) =
    Work.mk (a.driver + (b.driver + c.driver)) (a.pushes + (b.pushes + c.pushes))
      (a.expanded + (b.expanded + c.expanded)) (a.flushed + (b.flushed + c.flushed))
  simp only [Nat.add_assoc]

@[simp] theorem Work.zero_driver : (0 : Work).driver = 0 := rfl
@[simp] theorem Work.zero_pushes : (0 : Work).pushes = 0 := rfl
@[simp] theorem Work.zero_expanded : (0 : Work).expanded = 0 := rfl
@[simp] theorem Work.zero_flushed : (0 : Work).flushed = 0 := rfl

variable {Q : Type u} [BEq Q] [Hashable Q]

structure Config (ops : DFSOps.{u,v,w} Q) where
  aux : ops.Aux
  roots : List Q
  stack : List (DFSStep Q ops.Position)

def newFrame (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ)
    (q : Q) {P : Type w} (pos : P) (acc : ℕ) : DFSStep Q P :=
  { state := q, pos := pos, acc := acc, succ := (expand q).1,
    succMarks := (expand q).2.1, succOpts := (expand q).2.2, idx := 0 }

def rootMarks : Std.HashSet ℕ := Std.HashSet.emptyWithCapacity 0

/-- One actual branch of the two nested driver loops.  `retired` is the
number of live-stack elements consumed by this refinement's POP loop. -/
inductive Step (ops : DFSOps.{u,v,w} Q) (succs : Q → Array Q)
    (edgeMarks : Q → Q → Std.HashSet ℕ)
    (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ)
    (retired : ops.Aux → DFSStep Q ops.Position → ℕ) :
    Config ops → Config ops → Work → Prop
  | rootSkip (aux : ops.Aux) (q : Q) (roots : List Q)
      (known : ops.getStatus aux q ≠ .unknown) :
      Step ops succs edgeMarks expand retired ⟨aux, q :: roots, []⟩
        ⟨aux, roots, []⟩ ⟨1, 0, 0, 0⟩
  | rootEnter (aux : ops.Aux) (q : Q) (roots : List Q)
      (fresh : ops.getStatus aux q = .unknown) :
      Step ops succs edgeMarks expand retired ⟨aux, q :: roots, []⟩
        ⟨(ops.push aux q rootMarks).1, roots, [newFrame expand q (ops.push aux q rootMarks).2 0]⟩
        ⟨1, 1, (expand q).1.size, 0⟩
  | dead (aux : ops.Aux) (roots : List Q)
      (frame : DFSStep Q ops.Position) (rest : List (DFSStep Q ops.Position))
      (pending : frame.idx < frame.succ.size)
      (dead : ops.getStatus aux frame.succ[frame.idx] = .dead) :
      Step ops succs edgeMarks expand retired ⟨aux, roots, frame :: rest⟩
        ⟨aux, roots, {frame with idx := frame.idx + 1} :: rest⟩ ⟨1, 0, 0, 0⟩
  | live (aux : ops.Aux) (roots : List Q)
      (frame : DFSStep Q ops.Position) (rest : List (DFSStep Q ops.Position))
      (pending : frame.idx < frame.succ.size)
      (live : ops.getStatus aux frame.succ[frame.idx] = .live)
      (continues : (ops.update aux frame.succMarks[frame.idx]! frame.succ[frame.idx]).2 = false) :
      Step ops succs edgeMarks expand retired ⟨aux, roots, frame :: rest⟩
        ⟨(ops.update aux frame.succMarks[frame.idx]! frame.succ[frame.idx]).1,
          roots, {frame with idx := frame.idx + 1} :: rest⟩ ⟨1, 0, 0, 0⟩
  | enter (aux : ops.Aux) (roots : List Q)
      (frame : DFSStep Q ops.Position) (rest : List (DFSStep Q ops.Position))
      (pending : frame.idx < frame.succ.size)
      (fresh : ops.getStatus aux frame.succ[frame.idx] = .unknown) :
      Step ops succs edgeMarks expand retired ⟨aux, roots, frame :: rest⟩
        ⟨(ops.push aux frame.succ[frame.idx] frame.succMarks[frame.idx]!).1, roots,
          newFrame expand frame.succ[frame.idx]
            (ops.push aux frame.succ[frame.idx] frame.succMarks[frame.idx]!).2
            (marksToBitmask frame.succMarks[frame.idx]!) ::
              {frame with idx := frame.idx + 1} :: rest⟩
        ⟨1, 1, (expand frame.succ[frame.idx]).1.size, 0⟩
  | leave (aux : ops.Aux) (roots : List Q)
      (frame : DFSStep Q ops.Position) (rest : List (DFSStep Q ops.Position))
      (exhausted : ¬ frame.idx < frame.succ.size)
      (continues : (ops.pop succs edgeMarks aux frame).2 = false) :
      Step ops succs edgeMarks expand retired ⟨aux, roots, frame :: rest⟩
        ⟨(ops.pop succs edgeMarks aux frame).1, roots, rest⟩
        ⟨1, 0, 0, retired aux frame⟩

/-- Any finite prefix of the concrete driver, including a full run. -/
inductive Trace (ops : DFSOps.{u,v,w} Q) (succs : Q → Array Q)
    (edgeMarks : Q → Q → Std.HashSet ℕ)
    (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ)
    (retired : ops.Aux → DFSStep Q ops.Position → ℕ) :
    Config ops → Config ops → Work → Prop
  | refl (c) : Trace ops succs edgeMarks expand retired c c 0
  | step {a b c x y}
      (head : Step ops succs edgeMarks expand retired a b x)
      (tail : Trace ops succs edgeMarks expand retired b c y) :
      Trace ops succs edgeMarks expand retired a c (x + y)

variable {ops : DFSOps.{u,v,w} Q} {succs : Q → Array Q}
variable {edgeMarks : Q → Q → Std.HashSet ℕ}
variable {expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ}
variable {retired : ops.Aux → DFSStep Q ops.Position → ℕ}

theorem Trace.append {a b c : Config ops} {x y : Work}
    (h : Trace ops succs edgeMarks expand retired a b x)
    (ht : Trace ops succs edgeMarks expand retired b c y) :
    Trace ops succs edgeMarks expand retired a c (x + y) := by
  induction h with
  | refl => simpa using ht
  | step head _ ih => simpa only [Work.add_assoc] using Trace.step head (ih ht)

theorem Step.wellFormed (L : LawfulDFSOps ops) {a b : Config ops} {cost : Work}
    (h : Step ops succs edgeMarks expand retired a b cost) (ha : L.WellFormed a.aux) :
    L.WellFormed b.aux := by
  cases h with
  | rootSkip => exact ha
  | rootEnter aux q roots fresh => exact L.wf_push aux q rootMarks fresh ha
  | dead => exact ha
  | live aux roots frame rest pending live continues => exact L.wf_update _ _ _ ha
  | enter aux roots frame rest pending fresh => exact L.wf_push _ _ _ fresh ha
  | leave => exact L.wf_pop _ _ _ _ ha

theorem Trace.wellFormed (L : LawfulDFSOps ops) {a b : Config ops} {cost : Work}
    (h : Trace ops succs edgeMarks expand retired a b cost) (ha : L.WellFormed a.aux) :
    L.WellFormed b.aux := by
  induction h with
  | refl => exact ha
  | step head _ ih => exact ih (head.wellFormed L ha)

/-- A live frame is allocated only by a fresh push; backtracking frees it.
This applies to every prefix, without a completed-run hypothesis. -/
theorem Trace.stack_bound {a b : Config ops} {cost : Work}
    (h : Trace ops succs edgeMarks expand retired a b cost) :
    b.stack.length ≤ a.stack.length + cost.pushes := by
  have hs : ∀ {a b : Config ops} {cost : Work},
      Step ops succs edgeMarks expand retired a b cost →
      b.stack.length ≤ a.stack.length + cost.pushes := by
    intro a b cost step
    cases step <;> simp only [List.length_cons, List.length_nil] <;> omega
  induction h with
  | refl => simp
  | @step a mid b x y head tail ih =>
      have hh := hs head
      change b.stack.length ≤ a.stack.length + (x.pushes + y.pushes)
      omega

variable [Fintype Q] [LawfulBEq Q]

noncomputable def unknownWeight (ops : DFSOps.{u,v,w} Q) (weight : Q → ℕ)
    (aux : ops.Aux) : ℕ := by
  classical
  exact ∑ q, if ops.getStatus aux q = .unknown then weight q else 0

theorem unknownWeight_push (L : LawfulDFSOps ops) (weight : Q → ℕ)
    (aux : ops.Aux) (q : Q) (marks : Std.HashSet ℕ)
    (fresh : ops.getStatus aux q = .unknown) :
    unknownWeight ops weight (ops.push aux q marks).1 + weight q =
      unknownWeight ops weight aux := by
  classical
  have hfun : (fun x => if ops.getStatus (ops.push aux q marks).1 x = .unknown then weight x else 0) =
      Function.update (fun x => if ops.getStatus aux x = .unknown then weight x else 0) q 0 := by
    funext x
    rw [L.push_status]
    by_cases hx : x = q
    · subst x
      simp [Function.update]
    · simp [Function.update, hx]
  unfold unknownWeight
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ q)]
  have hsum := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ q)
    (fun x => if ops.getStatus aux x = .unknown then weight x else 0)
  simp only [fresh, ite_true, zero_add] at hsum ⊢
  omega

omit [LawfulBEq Q] in
theorem unknownWeight_update (L : LawfulDFSOps ops) (weight : Q → ℕ)
    (aux : ops.Aux) (marks : Std.HashSet ℕ) (q : Q) :
    unknownWeight ops weight (ops.update aux marks q).1 = unknownWeight ops weight aux := by
  classical
  simp only [unknownWeight, L.update_status]

omit [LawfulBEq Q] in
theorem unknownWeight_pop (L : LawfulDFSOps ops) (weight : Q → ℕ)
    (aux : ops.Aux) (frame : DFSStep Q ops.Position) (ha : L.WellFormed aux) :
    unknownWeight ops weight (ops.pop succs edgeMarks aux frame).1 = unknownWeight ops weight aux := by
  classical
  apply Finset.sum_congr rfl
  intro q _
  rcases L.pop_status succs edgeMarks aux frame q ha with h | ⟨h, h'⟩
  · rw [h]
  · simp [h, h']

noncomputable def potential (ops : DFSOps.{u,v,w} Q)
    (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ) (c : Config ops) : ℕ :=
  c.roots.length + unknownWeight ops (fun q => (expand q).1.size + 1) c.aux +
    c.stack.length + stackPending c.stack

/-- Each driver branch uses exactly one unit of the potential. -/
theorem Step.potential_eq (L : LawfulDFSOps ops) {a b : Config ops} {cost : Work}
    (h : Step ops succs edgeMarks expand retired a b cost) (ha : L.WellFormed a.aux) :
    cost.driver + potential ops expand b = potential ops expand a := by
  cases h with
  | rootSkip => simp [potential]; omega
  | rootEnter aux q roots fresh =>
      have hu := unknownWeight_push L (fun q => (expand q).1.size + 1) aux q rootMarks fresh
      simp only [potential, List.length_cons, List.length_nil, stackPending, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, newFrame, Nat.sub_zero] at *
      omega
  | dead aux roots frame rest pending dead =>
      simp only [potential, List.length_cons, stackPending, List.map_cons, List.sum_cons]
      omega
  | live aux roots frame rest pending live continues =>
      rw [potential, unknownWeight_update L]
      simp only [potential, List.length_cons, stackPending, List.map_cons, List.sum_cons]
      omega
  | enter aux roots frame rest pending fresh =>
      have hu := unknownWeight_push L (fun q => (expand q).1.size + 1) aux frame.succ[frame.idx]
        frame.succMarks[frame.idx]! fresh
      simp only [potential, List.length_cons, stackPending, List.map_cons, List.sum_cons,
        newFrame, Nat.sub_zero] at *
      omega
  | leave aux roots frame rest exhausted continues =>
      rw [potential, unknownWeight_pop L _ _ _ ha]
      simp only [potential, List.length_cons, stackPending, List.map_cons, List.sum_cons]
      omega

/-- Fresh-frame and expansion counts are exact consumption of the unknown
vertex and unknown-adjacency budgets. -/
theorem Step.discovery (L : LawfulDFSOps ops) {a b : Config ops} {cost : Work}
    (h : Step ops succs edgeMarks expand retired a b cost) (ha : L.WellFormed a.aux) :
    cost.pushes + unknownWeight ops (fun _ => 1) b.aux = unknownWeight ops (fun _ => 1) a.aux ∧
    cost.expanded + unknownWeight ops (fun q => (expand q).1.size) b.aux =
      unknownWeight ops (fun q => (expand q).1.size) a.aux := by
  cases h with
  | rootSkip => simp
  | rootEnter aux q roots fresh =>
      exact ⟨by simpa only [Nat.add_comm] using unknownWeight_push L (fun _ => 1) aux q rootMarks fresh,
        by simpa only [Nat.add_comm] using
          unknownWeight_push L (fun q => (expand q).1.size) aux q rootMarks fresh⟩
  | dead => simp
  | live aux roots frame rest pending live continues =>
      simp only [Nat.zero_add, unknownWeight_update L]
      trivial
  | enter aux roots frame rest pending fresh =>
      exact ⟨by simpa only [Nat.add_comm] using
          unknownWeight_push L (fun _ => 1) aux frame.succ[frame.idx] frame.succMarks[frame.idx]! fresh,
        by simpa only [Nat.add_comm] using
          (unknownWeight_push L (fun q => (expand q).1.size)
            aux frame.succ[frame.idx] frame.succMarks[frame.idx]! fresh)⟩
  | leave aux roots frame rest exhausted continues =>
      simp only [Nat.zero_add, unknownWeight_pop L _ _ _ ha]
      trivial

theorem Trace.accounting (L : LawfulDFSOps ops) {a b : Config ops} {cost : Work}
    (h : Trace ops succs edgeMarks expand retired a b cost) (ha : L.WellFormed a.aux) :
    cost.driver + potential ops expand b = potential ops expand a ∧
    cost.pushes + unknownWeight ops (fun _ => 1) b.aux = unknownWeight ops (fun _ => 1) a.aux ∧
    cost.expanded + unknownWeight ops (fun q => (expand q).1.size) b.aux =
      unknownWeight ops (fun q => (expand q).1.size) a.aux := by
  induction h with
  | refl => simp
  | @step a mid b x y head tail ih =>
      obtain ⟨ht, hp, he⟩ := ih (head.wellFormed L ha)
      have hs := head.potential_eq L ha
      obtain ⟨hpush, hexpand⟩ := head.discovery L ha
      change x.driver + y.driver + potential ops expand b = potential ops expand a ∧
        x.pushes + y.pushes + unknownWeight ops (fun _ => 1) b.aux =
          unknownWeight ops (fun _ => 1) a.aux ∧
        x.expanded + y.expanded + unknownWeight ops (fun q => (expand q).1.size) b.aux =
          unknownWeight ops (fun q => (expand q).1.size) a.aux
      omega

omit [Fintype Q] [LawfulBEq Q] in
/-- Retirement is charged to the live-stack entries POP actually removes.
The only required equations are the implementation's local size equations. -/
theorem Trace.retirements (_L : LawfulDFSOps ops) (size : ops.Aux → ℕ)
    (hpush : ∀ aux q marks, size (ops.push aux q marks).1 = size aux + 1)
    (hupdate : ∀ aux marks q, size (ops.update aux marks q).1 = size aux)
    (hpop : ∀ aux frame, size (ops.pop succs edgeMarks aux frame).1 + retired aux frame = size aux)
    {a b : Config ops} {cost : Work}
    (h : Trace ops succs edgeMarks expand retired a b cost) :
    cost.flushed + size b.aux = size a.aux + cost.pushes := by
  have hs : ∀ {a b : Config ops} {cost : Work},
      Step ops succs edgeMarks expand retired a b cost →
      cost.flushed + size b.aux = size a.aux + cost.pushes := by
    intro a b cost step
    cases step with
    | rootSkip => simp
    | rootEnter => simp only [Nat.zero_add, hpush]
    | dead => simp
    | live => simp only [Nat.zero_add, Nat.add_zero, hupdate]
    | enter => simp only [Nat.zero_add, hpush]
    | leave aux roots frame rest exhausted continues =>
        simpa only [Nat.add_zero, Nat.add_comm] using hpop aux frame
  induction h with
  | refl => simp
  | @step a mid b x y head tail ih =>
      have hh := hs head
      change x.flushed + y.flushed + size b.aux = size a.aux + (x.pushes + y.pushes)
      omega

def edgeCount (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ) : ℕ :=
  ∑ q, (expand q).1.size

/-- All counts and the live DFS frame count are bounded at every prefix.
There is no completed-run or SCC-correctness assumption in this theorem. -/
theorem Trace.bounds (L : LawfulDFSOps ops)
    (hwf : L.WellFormed ops.initAux)
    (hinit : ∀ q, ops.getStatus ops.initAux q = .unknown)
    {roots : List Q} {c : Config ops} {cost : Work}
    (h : Trace ops succs edgeMarks expand retired ⟨ops.initAux, roots, []⟩ c cost) :
    cost.driver ≤ roots.length + Fintype.card Q + edgeCount expand ∧
    cost.pushes ≤ Fintype.card Q ∧ cost.expanded ≤ edgeCount expand ∧
    c.stack.length ≤ roots.length + Fintype.card Q + edgeCount expand := by
  classical
  obtain ⟨ht, hp, he⟩ := h.accounting L hwf
  have hunit : unknownWeight ops (fun _ => 1) ops.initAux = Fintype.card Q := by
    simp [unknownWeight, hinit]
  have hdegree : unknownWeight ops (fun q => (expand q).1.size) ops.initAux = edgeCount expand := by
    simp [unknownWeight, hinit, edgeCount]
  have hpotential : potential ops expand ⟨ops.initAux, roots, []⟩ =
      roots.length + Fintype.card Q + edgeCount expand := by
    simp [potential, unknownWeight, hinit, edgeCount, stackPending,
      Finset.sum_add_distrib, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hstack : c.stack.length ≤ potential ops expand c := by
    unfold potential
    omega
  change cost.driver + potential ops expand c =
    potential ops expand ⟨ops.initAux, roots, []⟩ at ht
  change cost.pushes + unknownWeight ops (fun _ => 1) c.aux =
    unknownWeight ops (fun _ => 1) ops.initAux at hp
  change cost.expanded + unknownWeight ops (fun q => (expand q).1.size) c.aux =
    unknownWeight ops (fun q => (expand q).1.size) ops.initAux at he
  rw [hpotential] at ht
  rw [hunit] at hp
  rw [hdegree] at he
  omega

end CompleteReachability.SCCTraversal
