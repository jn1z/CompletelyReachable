import Lasso.SCC.TarjanSCC
import CompleteReachability.SCCIntegration

/-!
# Correctness of the concrete Tarjan SCC enumeration

The backend is the Apache-licensed Lasso implementation retained in
`vendor/lasso`.  Its snapshot-free execution has the same output as the
recording execution used by the correctness proof.  The strengthened
enumeration invariant proves that the returned sets are nonempty, disjoint,
and exactly the mutual-reachability classes.  This module translates that
result to the adjacency-list interface used by the recognizer.

Hash tables in the backend serve as finite-table semantics in the RAM
refinement.  No constant-time hashing bound is asserted here.
-/

namespace CompleteReachability.SCCLasso

universe u v w

variable {Q : Type u}

abbrev graph (succs : Q → Array Q) : Graph Q := fun x y => y ∈ succs x

theorem path_iff (succs : Q → Array Q) (x y : Q) :
    Path (graph succs) x y ↔ x = y ∨ Lasso.Reaches succs x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hedge ih =>
        rcases ih with rfl | ih
        · exact Or.inr (.direct hedge)
        · exact Or.inr (ih.snoc (by simp) hedge)
  · intro h
    rcases h with rfl | h
    · exact .refl
    · induction h with
      | direct hedge => exact .single hedge
      | through hedge _ _ ih => exact (Relation.ReflTransGen.single hedge).trans ih

variable [BEq Q] [Hashable Q] [LawfulBEq Q] [LawfulHashable Q]

omit [LawfulBEq Q] [LawfulHashable Q] in
theorem internal_path {succs : Q → Array Q} {C : Std.HashSet Q}
    (h : Lasso.InternallyConnected succs C) {x y : Q} (hx : x ∈ C) (hy : y ∈ C) :
    Path (graph succs) x y := by
  apply (path_iff succs x y).mpr
  rcases h x hx y hy with heq | hp
  · exact Or.inl heq
  · exact Or.inr (hp.mono_succs (fun _ _ ht => (Array.mem_filter.mp ht).1))

/-- The backend returns components without retaining snapshots of old search states. -/
def sets (succs : Q → Array Q) (vertices : List Q) : List (Std.HashSet Q) :=
  Lasso.enumSCCsFast (Lasso.tarjanOps 0) (Lasso.tarjanView 0) succs (fun _ _ => ∅)
    (fun q => (succs q, (succs q).map (fun _ => ∅), #[])) vertices

def parts (succs : Q → Array Q) (vertices : List Q) : List (List Q) :=
  (sets succs vertices).map Std.HashSet.toList

theorem sets_eq (succs : Q → Array Q) (vertices : List Q) :
    sets succs vertices = Lasso.tarjanSCCs succs vertices := by
  unfold sets Lasso.tarjanSCCs
  rw [Lasso.enumSCCs_eq_enumSCCsFast]

theorem hashSet_nodup (C : Std.HashSet Q) : C.toList.Nodup := by
  apply C.distinct_toList.imp
  intro x y hxy heq
  subst y
  simp at hxy

/-- All result fields concern the output of the concrete Tarjan execution. -/
theorem partition [DecidableEq Q] [Inhabited Q] (succs : Q → Array Q)
    (vertices : List Q) (hvertices : ∀ q, q ∈ vertices) :
    SCCIntegration.Partition (graph succs) (parts succs vertices) := by
  let ops := Lasso.tarjanOps 0 (State := Q)
  let view := Lasso.tarjanView 0 (State := Q)
  let expand : Q → Array Q × Array (Std.HashSet Nat) × Array Nat :=
    fun q => (succs q, (succs q).map (fun _ => ∅), #[])
  have finite : Lasso.FiniteReach vertices succs := ⟨vertices, fun q _ => hvertices q⟩
  have coherent : Lasso.ExpandCoherent succs (fun _ _ => ∅) expand := fun _ => rfl
  have hwf := Lasso.enumWF_final ops view (Lasso.tarjanLowlinkLawful 0)
    (Lasso.tarjanLawful 0) (Lasso.liveWF_init 0) succs (fun _ _ => ∅) expand
    coherent vertices finite
  have hs := Lasso.tarjanSCCs_sound succs vertices finite
  let recorded := Lasso.enumRun ops view succs (fun _ _ => ∅) expand vertices
  have hsets : sets succs vertices = recorded.toList.map Prod.fst := by
    rw [sets_eq]
    rfl
  have nonempty : ∀ C ∈ sets succs vertices, ∃ q, q ∈ C := by
    intro C hC
    rw [hsets] at hC
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
    exact hwf.recorded_nonempty p (by simpa [recorded, Lasso.enumRun] using hp)
  have maximal : ∀ C ∈ sets succs vertices, ∀ x ∈ C, ∀ y,
      (x = y ∨ Lasso.Reaches succs x y) →
      (y = x ∨ Lasso.Reaches succs y x) → y ∈ C := by
    intro C hC
    rw [hsets] at hC
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
    exact hwf.recorded_maximal p (by simpa [recorded, Lasso.enumRun] using hp)
  have pairwise : (sets succs vertices).Pairwise
      (fun C D => ∀ q, q ∈ C → q ∈ D → False) := by
    rw [hsets, List.pairwise_map]
    exact hwf.recorded_pairwise
  have connected : ∀ C ∈ sets succs vertices, Lasso.InternallyConnected succs C := by
    rw [sets_eq]
    exact hs.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [parts, List.nodup_flatten]
    constructor
    · intro states hstates
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hstates
      exact hashSet_nodup C
    · rw [List.pairwise_map]
      apply pairwise.imp
      intro C D hCD
      rw [List.disjoint_left]
      intro q hq hq'
      exact hCD q (Std.HashSet.mem_toList.mp hq) (Std.HashSet.mem_toList.mp hq')
  · intro states hstates
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hstates
    obtain ⟨q, hq⟩ := nonempty C hC
    intro he
    have : q ∈ C.toList := Std.HashSet.mem_toList.mpr hq
    simp [he] at this
  · intro q
    let singleton : Std.HashSet Q := (∅ : Std.HashSet Q).insert q
    have hin : q ∈ singleton := by simp [singleton]
    have hconn : Lasso.InternallyConnected succs singleton := by
      intro x hx y hy
      have hxq : q = x := by simpa [singleton] using hx
      have hyq : q = y := by simpa [singleton] using hy
      exact Or.inl (hxq.symm.trans hyq)
    obtain ⟨C, hC, hsub⟩ := hs.2.2 singleton ⟨q, hin⟩ hconn
      (fun x _ => Lasso.Reachable.base (hvertices x))
    have hC' : C ∈ sets succs vertices := by rwa [sets_eq]
    exact ⟨C.toList, List.mem_map.mpr ⟨C, hC', rfl⟩,
      Std.HashSet.mem_toList.mpr (hsub q hin)⟩
  · intro states hstates x hx y
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hstates
    have hx' := Std.HashSet.mem_toList.mp hx
    change y ∈ C.toList ↔ Path (graph succs) x y ∧ Path (graph succs) y x
    constructor
    · intro hy
      have hy' := Std.HashSet.mem_toList.mp hy
      exact ⟨internal_path (connected C hC) hx' hy', internal_path (connected C hC) hy' hx'⟩
    · intro hxy
      exact Std.HashSet.mem_toList.mpr (maximal C hC x hx' y
        ((path_iff succs x y).mp hxy.1) ((path_iff succs y x).mp hxy.2))

end CompleteReachability.SCCLasso
