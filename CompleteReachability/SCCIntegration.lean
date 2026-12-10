import CompleteReachability.ComponentKStorage
import CompleteReachability.ComponentOutput

/-!
# Converting a computed SCC partition to the recognizer's interface

The partition supplied to this module is the result of an SCC computation.
Its proof fields describe that result; they are not additional graph-search
instructions.  The three passes below assign component owners, mark components
with an outgoing edge, and retain the sink lists.  Their counters count actual
list iterations and indexed writes in the same array/list RAM model as the
recognizer.  In particular, component ownership is built by one assignment
per vertex, not by repeatedly searching the list of components.
-/

namespace CompleteReachability.SCCIntegration

open ComponentMaintenance DraftV30

universe u v
variable {Q : Type u}

abbrev edgeGraph (edges : List (Q × Q)) : Graph Q := KStorage.storedGraph edges

/-- The representation returned by a proved SCC search. -/
structure Partition (G : Graph Q) (parts : List (List Q)) : Prop where
  nodup : parts.flatten.Nodup
  nonempty : ∀ states ∈ parts, states ≠ []
  cover : ∀ q, ∃ states ∈ parts, q ∈ states
  exact : ∀ states ∈ parts, ∀ x ∈ states, ∀ y,
    y ∈ states ↔ componentSetoid G x y

theorem forall₂_perm_flatten {left right : List (List Q)}
    (h : List.Forall₂ List.Perm left right) : left.flatten.Perm right.flatten := by
  induction h with
  | nil => exact .refl _
  | cons hp _ ih => exact hp.append ih

theorem forall₂_perm_left {left right : List (List Q)}
    (h : List.Forall₂ List.Perm left right) {states : List Q} (hs : states ∈ left) :
    ∃ other ∈ right, states.Perm other := by
  revert hs
  induction h with
  | nil => intro hs; simp at hs
  | @cons first second left right hp hrest ih =>
      intro hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨second,List.mem_cons_self,hp⟩
      · obtain ⟨other,ho,hperm⟩ := ih hs
        exact ⟨other,List.mem_cons_of_mem _ ho,hperm⟩

theorem forall₂_perm_right {left right : List (List Q)}
    (h : List.Forall₂ List.Perm left right) {states : List Q} (hs : states ∈ right) :
    ∃ other ∈ left, other.Perm states := by
  revert hs
  induction h with
  | nil => intro hs; simp at hs
  | @cons first second left right hp hrest ih =>
      intro hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨first,List.mem_cons_self,hp⟩
      · obtain ⟨other,ho,hperm⟩ := ih hs
        exact ⟨other,List.mem_cons_of_mem _ ho,hperm⟩

/-- Hash-set enumeration and stack-pop order may represent the same returned
components.  The conversion is insensitive to the vertex order in each list. -/
theorem Partition.of_forall₂_perm {G : Graph Q} {left right : List (List Q)}
    (h : Partition G left) (hp : List.Forall₂ List.Perm left right) :
    Partition G right := by
  refine ⟨(forall₂_perm_flatten hp).nodup_iff.mp h.nodup, ?_, ?_, ?_⟩
  · intro states hs hnil
    obtain ⟨original,ho,hperm⟩ := forall₂_perm_right hp hs
    have hz : original.length = 0 := by simpa only [hnil, List.length_nil] using hperm.length_eq
    exact h.nonempty original ho (List.length_eq_zero_iff.mp hz)
  · intro q
    obtain ⟨states,hs,hq⟩ := h.cover q
    obtain ⟨other,ho,hperm⟩ := forall₂_perm_left hp hs
    exact ⟨other,ho,hperm.mem_iff.mp hq⟩
  · intro states hs x hx y
    obtain ⟨original,ho,hperm⟩ := forall₂_perm_right hp hs
    exact hperm.mem_iff.symm.trans (h.exact original ho x (hperm.mem_iff.mpr hx) y)

theorem path_equiv_iff {R : Type v} (e : Q ≃ R) {G : Graph Q} {H : Graph R}
    (hedge : ∀ x y, G x y ↔ H (e x) (e y)) (x y : Q) :
    Path G x y ↔ Path H (e x) (e y) := by
  constructor
  · exact Relation.ReflTransGen.lift e (fun a b hab => (hedge a b).mp hab) _ _
  · intro hp
    have h := Relation.ReflTransGen.lift e.symm
      (fun a b hab => (hedge (e.symm a) (e.symm b)).mpr (by simpa using hab)) _ _ hp
    change Path G (e.symm (e x)) (e.symm (e y)) at h
    simpa only [Equiv.symm_apply_apply] using h

/-- Transport from the indexed input representation to the original vertex
type.  Each returned vertex is converted once by the indexing equivalence. -/
theorem Partition.map_equiv {R : Type v} (e : Q ≃ R) {G : Graph Q} {H : Graph R}
    (hedge : ∀ x y, G x y ↔ H (e x) (e y)) {parts : List (List Q)}
    (h : Partition G parts) : Partition H (parts.map (List.map e)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hflat : (parts.map (List.map e)).flatten = parts.flatten.map e := by
      clear h
      induction parts with
      | nil => rfl
      | cons states rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    rw [hflat]
    exact h.nodup.map e.injective
  · intro states hs hnil
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hs
    have hz := congrArg List.length hnil
    simp only [List.length_map, List.length_nil] at hz
    exact h.nonempty original ho (List.length_eq_zero_iff.mp hz)
  · intro q
    obtain ⟨states,hs,hq⟩ := h.cover (e.symm q)
    exact ⟨states.map e, List.mem_map.mpr ⟨states,hs,rfl⟩,
      List.mem_map.mpr ⟨e.symm q,hq,e.apply_symm_apply q⟩⟩
  · intro states hs x hx y
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,rfl⟩ := e.surjective y
    have hm : e r ∈ original.map e ↔ r ∈ original := by
      constructor
      · intro hr
        obtain ⟨z,hz,heq⟩ := List.mem_map.mp hr
        exact e.injective heq ▸ hz
      · exact fun hr => List.mem_map.mpr ⟨r,hr,rfl⟩
    rw [hm]
    exact (h.exact original ho q hq r).trans
      (and_congr (path_equiv_iff e hedge q r) (path_equiv_iff e hedge r q))

def Groups (G : Graph Q) (parts : List (List Q)) : Prop :=
  ∀ states ∈ parts, ∀ x ∈ states, ∀ y,
    y ∈ states ↔ componentSetoid G x y

variable [DecidableEq Q]

/-- A list traversal assigning one representative to each listed vertex. -/
def assign (root : Q) : List Q → (Q → Q) → (Q → Q) × ℕ
  | [], owner => (owner, 0)
  | q :: rest, owner =>
      let result := assign root rest (Function.update owner q root)
      (result.1, result.2 + 1)

theorem assign_work (root : Q) (states : List Q) (owner : Q → Q) :
    (assign root states owner).2 = states.length := by
  induction states generalizing owner with
  | nil => rfl
  | cons q rest ih => simp only [assign, ih, List.length_cons]

theorem assign_apply (root : Q) (states : List Q) (owner : Q → Q) (q : Q) :
    (assign root states owner).1 q = if q ∈ states then root else owner q := by
  induction states generalizing owner with
  | nil => simp [assign]
  | cons x rest ih =>
      rw [assign, ih]
      by_cases hrest : q ∈ rest
      · simp [hrest]
      · by_cases hqx : q = x
        · subst q; simp [hrest]
        · simp [hrest, hqx, Function.update]

/-- Component lists may be processed in either order.  This version processes
the tail first and assigns the head's root to its vertices while returning. -/
def ownerPass : List (List Q) → (Q → Q) × ℕ
  | [] => (id, 0)
  | [] :: rest =>
      let result := ownerPass rest
      (result.1, result.2 + 1)
  | (root :: states) :: rest =>
      let result := ownerPass rest
      let assigned := assign root (root :: states) result.1
      (assigned.1, result.2 + assigned.2 + 1)

theorem ownerPass_work (parts : List (List Q)) :
    (ownerPass parts).2 = parts.flatten.length + parts.length := by
  induction parts with
  | nil => rfl
  | cons states rest ih =>
      cases states with
      | nil => simp [ownerPass, ih, Nat.add_assoc]
      | cons root states =>
          simp only [ownerPass, assign_work, ih, List.flatten_cons,
            List.length_append, List.length_cons]
          omega

/-- Maximum simultaneously active nonempty recursive frames during the owner
pass.  The recursive tail and its subsequent assignment run consecutively. -/
def ownerFrames : List (List Q) → ℕ
  | [] => 0
  | [] :: rest => ownerFrames rest + 1
  | (root :: states) :: rest => max (ownerFrames rest) (root :: states).length + 1

theorem ownerFrames_le (parts : List (List Q)) :
    ownerFrames parts ≤ (ownerPass parts).2 := by
  induction parts with
  | nil => exact le_rfl
  | cons states rest ih =>
      cases states with
      | nil => simpa only [ownerFrames, ownerPass] using Nat.add_le_add_right ih 1
      | cons root states =>
          have hm : max (ownerFrames rest) (root :: states).length ≤
              (ownerPass rest).2 + (root :: states).length :=
            max_le (by omega) (by omega)
          simpa only [ownerFrames, ownerPass, assign_work] using Nat.add_le_add_right hm 1

theorem ownerPass_related {G : Graph Q} (parts : List (List Q))
    (hparts : Groups G parts) (q : Q) :
    componentSetoid G q ((ownerPass parts).1 q) := by
  revert hparts
  induction parts with
  | nil => intro _; exact (componentSetoid G).refl q
  | cons states rest ih =>
      intro hparts
      have hrest : Groups G rest := fun xs hxs => hparts xs (List.mem_cons_of_mem _ hxs)
      cases states with
      | nil => exact ih hrest
      | cons root states =>
          by_cases hq : q ∈ root :: states
          · have hrq := (hparts (root :: states) (List.mem_cons_self) root
              (List.mem_cons_self) q).mp hq
            simpa only [ownerPass, assign_apply, ite_eq_left hq] using
              (componentSetoid G).symm hrq
          · simpa only [ownerPass, assign_apply, ite_eq_right hq] using ih hrest

theorem ownerPass_eq_of_related {G : Graph Q} (parts : List (List Q))
    (hparts : Groups G parts) {q r : Q} (hqr : componentSetoid G q r)
    (hcover : ∃ states ∈ parts, q ∈ states) :
    (ownerPass parts).1 q = (ownerPass parts).1 r := by
  revert hparts hcover
  induction parts with
  | nil => intro _ hcover; simp at hcover
  | cons states rest ih =>
      intro hparts hcover
      have hrest : Groups G rest := fun xs hxs => hparts xs (List.mem_cons_of_mem _ hxs)
      by_cases hq : q ∈ states
      · have hr := (hparts states List.mem_cons_self q hq r).mpr hqr
        cases states with
        | nil => simp at hq
        | cons root states => simp only [ownerPass, assign_apply, ite_eq_left hq, ite_eq_left hr]
      · have hr : r ∉ states := by
          intro hr
          exact hq ((hparts states List.mem_cons_self r hr q).mpr
            ((componentSetoid G).symm hqr))
        have hcoverRest : ∃ xs ∈ rest, q ∈ xs := by
          obtain ⟨xs, hxs, hqx⟩ := hcover
          rcases List.mem_cons.mp hxs with rfl | hxs
          · exact False.elim (hq hqx)
          · exact ⟨xs, hxs, hqx⟩
        have heq := ih hrest hcoverRest
        cases states with
        | nil => exact heq
        | cons root states =>
            simpa only [ownerPass, assign_apply, ite_eq_right hq, ite_eq_right hr] using heq

theorem Partition.owner_correct {G : Graph Q} {parts : List (List Q)}
    (h : Partition G parts) (x y : Q) :
    (ownerPass parts).1 x = (ownerPass parts).1 y ↔ componentSetoid G x y := by
  constructor
  · intro heq
    have hx := ownerPass_related parts h.exact x
    have hy := ownerPass_related parts h.exact y
    rw [← heq] at hy
    exact (componentSetoid G).trans hx ((componentSetoid G).symm hy)
  · intro hxy
    exact ownerPass_eq_of_related parts h.exact hxy (h.cover x)

def flagStep (owner : Q → Q) (edge : Q × Q) (flags : Q → Bool) : Q → Bool :=
  if owner edge.1 = owner edge.2 then flags
  else Function.update flags (owner edge.1) false

theorem flagStep_true (owner : Q → Q) (x y c : Q) (flags : Q → Bool) :
    flagStep owner (x,y) flags c = true ↔
      flags c = true ∧ (owner x = c → owner x = owner y) := by
  by_cases hxy : owner x = owner y
  · simp [flagStep, hxy]
  · by_cases hc : c = owner x
    · subst c; simp [flagStep, hxy]
    · have hxc : owner x ≠ c := Ne.symm hc
      simp [flagStep, hxy, Function.update, hc, hxc]

/-- Every stored edge occurrence is scanned once, including duplicates. -/
def flagPass (owner : Q → Q) : List (Q × Q) → (Q → Bool) → (Q → Bool) × ℕ
  | [], flags => (flags, 0)
  | edge :: rest, flags =>
      let result := flagPass owner rest (flagStep owner edge flags)
      (result.1, result.2 + 1)

theorem flagPass_work (owner : Q → Q) (edges : List (Q × Q)) (flags : Q → Bool) :
    (flagPass owner edges flags).2 = edges.length := by
  induction edges generalizing flags with
  | nil => rfl
  | cons edge rest ih => simp only [flagPass, ih, List.length_cons]

theorem flagPass_true (owner : Q → Q) (edges : List (Q × Q)) (flags : Q → Bool) (c : Q) :
    (flagPass owner edges flags).1 c = true ↔
      flags c = true ∧ ∀ x y, (x,y) ∈ edges → owner x = c → owner x = owner y := by
  induction edges generalizing flags with
  | nil => simp [flagPass]
  | cons edge rest ih =>
      rcases edge with ⟨x,y⟩
      rw [flagPass, ih, flagStep_true]
      constructor
      · rintro ⟨⟨hflag,hhead⟩,hrest⟩
        refine ⟨hflag, ?_⟩
        intro u v huv huc
        rcases List.mem_cons.mp huv with heq | huv
        · cases heq; exact hhead huc
        · exact hrest u v huv huc
      · rintro ⟨hflag, hall⟩
        exact ⟨⟨hflag, hall x y List.mem_cons_self⟩,
          fun u v huv => hall u v (List.mem_cons_of_mem _ huv)⟩

def sinkFlags (owner : Q → Q) (edges : List (Q × Q)) (q : Q) : Bool :=
  (flagPass owner edges (fun _ => true)).1 (owner q)

theorem sinkFlags_true (owner : Q → Q) (edges : List (Q × Q)) (q : Q) :
    sinkFlags owner edges q = true ↔
      ∀ x y, (x,y) ∈ edges → owner x = owner q → owner x = owner y := by
  simp [sinkFlags, flagPass_true]

variable [Fintype Q]

theorem sinkFlags_correct (owner : Q → Q) (edges : List (Q × Q))
    (howner : ∀ x y, owner x = owner y ↔ componentSetoid (edgeGraph edges) x y)
    (q : Q) :
    sinkFlags owner edges q = true ↔
      Sink (edgeGraph edges) (component (edgeGraph edges) q) := by
  rw [sinkFlags_true, sink_component_iff_closed]
  constructor
  · intro h x hx y hxy
    have hxq : owner x = owner q := ((howner q x).mpr (mem_component.mp hx)).symm
    exact mem_component.mpr ((howner q y).mp (hxq.symm.trans (h x y hxy hxq)))
  · intro h x y hxy hxq
    have hx := mem_component.mpr ((howner q x).mp hxq.symm)
    have hy := h x hx y hxy
    exact hxq.trans ((howner q y).mpr (mem_component.mp hy))

theorem Partition.component_eq {G : Graph Q} {parts : List (List Q)}
    (h : Partition G parts) {states : List Q} (hs : states ∈ parts)
    {q : Q} (hq : q ∈ states) : states.toFinset = component G q := by
  apply Finset.ext
  intro y
  rw [List.mem_toFinset, mem_component]
  exact h.exact states hs q hq y

def listFlag (flags : Q → Bool) : List Q → Bool
  | [] => false
  | q :: _ => flags q

/-- A single scan retains the lists whose component flag is true. -/
def sinkPass (flags : Q → Bool) : List (List Q) → List (List Q) × ℕ
  | [] => ([], 0)
  | states :: rest =>
      let result := sinkPass flags rest
      (if listFlag flags states then states :: result.1 else result.1, result.2 + 1)

omit [DecidableEq Q] [Fintype Q] in
theorem sinkPass_work (flags : Q → Bool) (parts : List (List Q)) :
    (sinkPass flags parts).2 = parts.length := by
  induction parts with
  | nil => rfl
  | cons states rest ih => simp only [sinkPass, ih, List.length_cons]

omit [DecidableEq Q] [Fintype Q] in
theorem sinkPass_mem (flags : Q → Bool) (parts : List (List Q)) (states : List Q) :
    states ∈ (sinkPass flags parts).1 ↔ states ∈ parts ∧ listFlag flags states = true := by
  induction parts with
  | nil => simp [sinkPass]
  | cons first rest ih =>
      by_cases hf : listFlag flags first = true
      · simp only [sinkPass, ite_eq_left hf, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hs,hflag⟩)
          · exact ⟨Or.inl rfl,hf⟩
          · exact ⟨Or.inr hs,hflag⟩
        · rintro ⟨rfl | hs,hflag⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hs,hflag⟩
      · simp only [sinkPass, ite_eq_right hf, List.mem_cons, ih]
        constructor
        · rintro ⟨hs,hflag⟩; exact ⟨Or.inr hs,hflag⟩
        · rintro ⟨rfl | hs,hflag⟩
          · exact False.elim (hf hflag)
          · exact ⟨hs,hflag⟩

omit [DecidableEq Q] [Fintype Q] in
theorem sinkPass_sublist (flags : Q → Bool) (parts : List (List Q)) :
    (sinkPass flags parts).1.Sublist parts := by
  induction parts with
  | nil => exact .refl _
  | cons states rest ih =>
      by_cases hf : listFlag flags states = true
      · simpa only [sinkPass, ite_eq_left hf] using List.Sublist.cons_cons states ih
      · simpa only [sinkPass, ite_eq_right hf] using List.Sublist.cons states ih

theorem Partition.listFlag_correct {edges : List (Q × Q)} {parts : List (List Q)}
    (h : Partition (edgeGraph edges) parts) {states : List Q} (hs : states ∈ parts) :
    listFlag (sinkFlags (ownerPass parts).1 edges) states = true ↔
      Sink (edgeGraph edges) states.toFinset := by
  cases states with
  | nil => exact False.elim (h.nonempty [] hs rfl)
  | cons q rest =>
      rw [listFlag, sinkFlags_correct _ _ h.owner_correct,
        ← h.component_eq hs List.mem_cons_self]

theorem Partition.sinkLists {edges : List (Q × Q)} {parts : List (List Q)}
    (h : Partition (edgeGraph edges) parts) :
    ComponentOutput.SinkLists (edgeGraph edges)
      (sinkPass (sinkFlags (ownerPass parts).1 edges) parts).1 := by
  refine ⟨(sinkPass_sublist _ _).flatten.nodup h.nodup, ?_, ?_⟩
  · intro states hs
    obtain ⟨hin,hflag⟩ := (sinkPass_mem _ _ _).mp hs
    exact (h.listFlag_correct hin).mp hflag
  · intro C hC
    obtain ⟨q,hq⟩ := hC.1
    obtain ⟨states,hs,hqs⟩ := h.cover q
    have hset : states.toFinset = C := (h.component_eq hs hqs).trans (hC.component_eq hq)
    refine ⟨states, (sinkPass_mem _ _ _).mpr ⟨hs,?_⟩, hset⟩
    exact (h.listFlag_correct hs).mpr (hset.symm ▸ hC)

theorem Partition.entries_eq_card {G : Graph Q} {parts : List (List Q)}
    (h : Partition G parts) : parts.flatten.length = Fintype.card Q := by
  have hset : parts.flatten.toFinset = Finset.univ := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_flatten]
    exact h.cover q
  rw [← List.toFinset_card_of_nodup h.nodup, hset, Finset.card_univ]

theorem Partition.number_le_card {G : Graph Q} {parts : List (List Q)}
    (h : Partition G parts) : parts.length ≤ Fintype.card Q := by
  rw [← h.entries_eq_card, List.length_flatten]
  simpa only [List.length_map] using List.length_le_sum_of_one_le
    (parts.map List.length) (by
      intro n hn
      obtain ⟨states,hs,rfl⟩ := List.mem_map.mp hn
      exact List.length_pos_iff.mpr (h.nonempty states hs))

/-- The counted wrapper work includes both array initializations, the owner
assignments, every input edge occurrence, and the sink-list scan. -/
def wrapperWork (edges : List (Q × Q)) (parts : List (List Q)) : ℕ :=
  2 * Fintype.card Q + (ownerPass parts).2 +
    (flagPass (ownerPass parts).1 edges (fun _ => true)).2 +
    (sinkPass (sinkFlags (ownerPass parts).1 edges) parts).2

theorem Partition.wrapperWork_le {edges : List (Q × Q)} {parts : List (List Q)}
    (h : Partition (edgeGraph edges) parts) :
    wrapperWork edges parts ≤ 5 * Fintype.card Q + edges.length := by
  have hn := h.number_le_card
  simp only [wrapperWork, ownerPass_work, flagPass_work, sinkPass_work,
    h.entries_eq_card]
  omega

structure Result (Q : Type u) where
  owner : Q → Q
  sink : Q → Bool
  lists : List (List Q)
  work : ℕ

/-- The actual three-pass conversion. The work field is assembled from the
counters returned by those passes; the two arrays are initialized once. -/
def finish (edges : List (Q × Q)) (parts : List (List Q)) : Result Q :=
  let owners := ownerPass parts
  let flags := flagPass owners.1 edges (fun _ => true)
  let sink := fun q => flags.1 (owners.1 q)
  let kept := sinkPass sink parts
  ⟨owners.1, sink, kept.1, 2 * Fintype.card Q + owners.2 + flags.2 + kept.2⟩

theorem finish_work (edges : List (Q × Q)) (parts : List (List Q)) :
    (finish edges parts).work = wrapperWork edges parts := rfl

theorem Partition.finish_componentsContract {edges : List (Q × Q)}
    {parts : List (List Q)} (h : Partition (edgeGraph edges) parts) :
    KStorage.ComponentsContract 5 edges (finish edges parts).owner
      (finish edges parts).sink (finish edges parts).work := by
  refine ⟨h.owner_correct, sinkFlags_correct _ _ h.owner_correct, ?_⟩
  rw [finish_work, KStorage.scanItems_length]
  have hw := h.wrapperWork_le
  omega

theorem Partition.finish_sinkLists {edges : List (Q × Q)}
    {parts : List (List Q)} (h : Partition (edgeGraph edges) parts) :
    ComponentOutput.SinkLists (edgeGraph edges) (finish edges parts).lists :=
  h.sinkLists

theorem Partition.finish_output_entries_le {edges : List (Q × Q)}
    {parts : List (List Q)} (h : Partition (edgeGraph edges) parts) :
    (finish edges parts).lists.flatten.length ≤ Fintype.card Q := by
  rw [← List.toFinset_card_of_nodup h.finish_sinkLists.disjoint]
  exact Finset.card_le_univ _

/-- Conservative RAM inventory for the wrapper.  The two indexed arrays use
two words per vertex together.  Each active pass frame has a constant budget
of eight words.  Summing the three passes' frame maxima is conservative because
the passes run consecutively.  The retained outer-list spine has two words per
node; the already computed component vertex lists are shared, not copied. -/
def wrapperWords (edges : List (Q × Q)) (parts : List (List Q)) : ℕ :=
  2 * Fintype.card Q + 8 * (ownerFrames parts + edges.length + parts.length) +
    2 * (finish edges parts).lists.length

theorem Partition.wrapperWords_le {edges : List (Q × Q)} {parts : List (List Q)}
    (h : Partition (edgeGraph edges) parts) :
    wrapperWords edges parts ≤ 28 * (Fintype.card Q + edges.length) := by
  have hk := h.number_le_card
  have hf := ownerFrames_le parts
  rw [ownerPass_work, h.entries_eq_card] at hf
  have hl : (finish edges parts).lists.length ≤ parts.length :=
    (sinkPass_sublist _ _).length_le
  unfold wrapperWords
  omega

end CompleteReachability.SCCIntegration
