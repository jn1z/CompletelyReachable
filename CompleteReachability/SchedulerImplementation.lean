import CompleteReachability.DraftV30
import CompleteReachability.GraphBounds
import Aesop

/-!
# The concrete reachability and candidate scheduler

`Step` is an explicit-stack semantics of Algorithm 2. A scan task schedules its
recursive visit before the image test; a fresh visit performs the inverse-list
pushes before its recursive outgoing visits. Repeated list entries are retained.
The assertions about reachability, counters, and candidate coverage are proved
invariants, not constructors of an execution.
-/

namespace CompleteReachability
namespace SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} [Fintype Q] [DecidableEq Q]

abbrev Adjacency (Q : Type u) := Q → List Q

def graph (G : Adjacency Q) : Graph Q := fun x y => y ∈ G x

def inverse (f : Q → Q) (q : Q) : List Q :=
  Finset.univ.toList.filter (fun x => f x = q)

@[simp] theorem mem_inverse (f : Q → Q) (x q : Q) : x ∈ inverse f q ↔ f x = q := by
  simp [inverse]

theorem inverse_perm (f : Q → Q) (q : Q) :
    (inverse f q).Perm (Finset.univ.filter (fun x => f x = q)).toList := by
  apply (List.perm_ext_iff_of_nodup
    ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
  intro x
  simp

def generated (f : Q → Q) (G : Adjacency Q) (q : Q) : List Q :=
  (inverse f q).flatMap (fun x => (G x).map f)

@[simp] theorem mem_generated (f : Q → Q) (G : Adjacency Q) (q t : Q) :
    t ∈ generated f G q ↔ ∃ x y, f x = q ∧ y ∈ G x ∧ f y = t := by
  simp only [generated, List.mem_flatMap, mem_inverse, List.mem_map]
  aesop

structure Row (Q : Type u) [DecidableEq Q] where
  reached : Finset Q
  ready : List Q
  missing : ℕ

inductive Task (Q : Type u)
  | visit (q : Q)
  | scan (u v : Q)
  | emit (u v : Q)
  deriving DecidableEq

def mark (f : Q → Q) (E : Finset Q) (G : Adjacency Q) (q : Q) (r : Row Q) : Row Q :=
  ⟨insert q r.reached, (generated f G q).reverse ++ r.ready,
    if q ∈ E then r.missing - 1 else r.missing⟩

def push (t : Q) (r : Row Q) : Row Q := ⟨r.reached, t :: r.ready, r.missing⟩

/-- One instruction of the explicit recursion stack of `Visit` and pair scans. -/
inductive Step (f : Q → Q) (E : Finset Q) (G : Adjacency Q) :
    Row Q → List (Task Q) → Row Q → List (Task Q) → Prop
  | seen {r : Row Q} {q : Q} {todo : List (Task Q)} (hq : q ∈ r.reached) :
      Step f E G r (.visit q :: todo) r todo
  | visit {r : Row Q} {q : Q} {todo : List (Task Q)} (hq : q ∉ r.reached) :
      Step f E G r (.visit q :: todo) (mark f E G q r)
        ((G q).map Task.visit ++ todo)
  | scanReached {r : Row Q} {x y : Q} {todo : List (Task Q)} (hx : x ∈ r.reached) :
      Step f E G r (.scan x y :: todo) r (.visit y :: .emit x y :: todo)
  | scanUnreached {r : Row Q} {x y : Q} {todo : List (Task Q)} (hx : x ∉ r.reached) :
      Step f E G r (.scan x y :: todo) r (.emit x y :: todo)
  | emitReached {r : Row Q} {x y : Q} {todo : List (Task Q)} (hx : f x ∈ r.reached) :
      Step f E G r (.emit x y :: todo) (push (f y) r) todo
  | emitUnreached {r : Row Q} {x y : Q} {todo : List (Task Q)} (hx : f x ∉ r.reached) :
      Step f E G r (.emit x y :: todo) r todo

inductive Execution (f : Q → Q) (E : Finset Q) (G : Adjacency Q) :
    Row Q → List (Task Q) → Row Q → List (Task Q) → Prop
  | refl (r : Row Q) (todo : List (Task Q)) : Execution f E G r todo r todo
  | tail {r s t : Row Q} {todo rest final : List (Task Q)}
      (previous : Execution f E G r todo s rest) (step : Step f E G s rest t final) :
      Execution f E G r todo t final

def PendingImage (todo : List (Task Q)) (x y : Q) : Prop :=
  .scan x y ∈ todo ∨ .emit x y ∈ todo

def Origin (f : Q → Q) (G : Adjacency Q) (e d t : Q) : Prop :=
  t = d ∨ ∃ x y, y ∈ G x ∧ Path (graph G) e (f x) ∧ f y = t

/-- The obligations still waiting on the concrete task stack. -/
structure Good (f : Q → Q) (E : Finset Q) (G : Adjacency Q) (e d : Q)
    (r : Row Q) (todo : List (Task Q)) : Prop where
  sound : ∀ q ∈ r.reached, Path (graph G) e q
  visitSound : ∀ q, Task.visit q ∈ todo → Path (graph G) e q
  scanValid : ∀ x y, Task.scan x y ∈ todo → y ∈ G x
  emitValid : ∀ x y, Task.emit x y ∈ todo → y ∈ G x
  counter : r.missing = (E \ r.reached).card
  root : e ∈ r.reached ∨ Task.visit e ∈ todo
  edges : ∀ x ∈ r.reached, ∀ y ∈ G x,
    y ∈ r.reached ∨ Task.visit y ∈ todo ∨ Task.scan x y ∈ todo
  origins : ∀ t ∈ r.ready, Origin f G e d t
  initial : d ∈ r.ready ∨ d ∈ r.reached
  images : ∀ x y, y ∈ G x → f x ∈ r.reached →
    f y ∈ r.ready ∨ f y ∈ r.reached ∨ PendingImage todo x y

omit [Fintype Q] in
theorem mark_counter {E R : Finset Q} {q : Q} (hq : q ∉ R) :
    (if q ∈ E then (E \ R).card - 1 else (E \ R).card) =
      (E \ insert q R).card := by
  have heq : E \ insert q R = (E \ R).erase q := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    aesop
  rw [heq]
  by_cases hE : q ∈ E
  · simp [hE, Finset.mem_sdiff.mpr ⟨hE, hq⟩]
  · have hnot : q ∉ E \ R := fun h => hE (Finset.mem_sdiff.mp h).1
    simp [hE, hnot]

/-- An instruction only enlarges Reached and prepends to Ready. -/
theorem Step.growth {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    r.reached ⊆ s.reached ∧ r.ready <:+ s.ready := by
  cases h with
  | visit => exact ⟨Finset.subset_insert _ _, List.suffix_append _ _⟩
  | emitReached => exact ⟨Finset.Subset.refl _, List.suffix_cons _ _⟩
  | seen | scanReached | scanUnreached | emitUnreached =>
      exact ⟨Finset.Subset.refl _, List.suffix_rfl⟩

theorem Step.reached_mono {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    r.reached ⊆ s.reached := h.growth.1

theorem Step.ready_mono {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    ∀ t ∈ r.ready, t ∈ s.ready := fun _ ht => h.growth.2.subset ht

theorem Good.step {f : Q → Q} {E : Finset Q} {G : Adjacency Q} {e d : Q}
    {r s : Row Q} {todo rest : List (Task Q)}
    (hg : Good f E G e d r todo) (h : Step f E G r todo s rest) :
    Good f E G e d s rest := by
  have hvalid : ∀ x y, PendingImage rest x y → y ∈ G x := by
    intro x y hxy
    have hbefore : PendingImage todo x y := by
      cases h <;> simp_all [PendingImage] <;> aesop
    exact hbefore.elim (hg.scanValid x y) (hg.emitValid x y)
  have hscan : ∀ x y, Task.scan x y ∈ rest → y ∈ G x :=
    fun x y hxy => hvalid x y (Or.inl hxy)
  have hemit : ∀ x y, Task.emit x y ∈ rest → y ∈ G x :=
    fun x y hxy => hvalid x y (Or.inr hxy)
  cases h with
  | @seen q todo hq =>
      refine ⟨hg.sound, ?_, hscan, hemit, hg.counter, ?_, ?_, hg.origins, hg.initial, ?_⟩
      · exact fun x hx => hg.visitSound x (List.mem_cons_of_mem _ hx)
      · have hr := hg.root
        simp only [List.mem_cons, Task.visit.injEq] at hr
        aesop
      · intro x hx y hxy
        have he := hg.edges x hx y hxy
        simp only [List.mem_cons, Task.visit.injEq, reduceCtorEq] at he
        aesop
      · intro x y hxy hx
        simpa [PendingImage] using hg.images x y hxy hx
  | @visit q todo hq =>
      have hqp : Path (graph G) e q := hg.visitSound q List.mem_cons_self
      refine ⟨?_, ?_, hscan, hemit, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hqp
        · exact hg.sound x hx
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
          cases heq
          exact hqp.tail hy
        · exact hg.visitSound x (List.mem_cons_of_mem _ hx)
      · simpa only [mark, hg.counter] using mark_counter (E := E) hq
      · have hr := hg.root
        simp only [List.mem_cons, Task.visit.injEq] at hr
        simp only [mark, Finset.mem_insert, List.mem_append]
        aesop
      · intro x hx y hxy
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr (Or.inl (List.mem_append_left _
            (List.mem_map.mpr ⟨y, hxy, rfl⟩)))
        · have he := hg.edges x hx y hxy
          simp only [List.mem_cons, Task.visit.injEq, reduceCtorEq] at he
          simp only [mark, Finset.mem_insert, List.mem_append]
          aesop
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · have ht' := (mem_generated f G q t).mp (List.mem_reverse.mp ht)
          obtain ⟨x, y, hfx, hxy, hfy⟩ := ht'
          exact Or.inr ⟨x, y, hxy, hfx.symm ▸ hqp, hfy⟩
        · exact hg.origins t ht
      · rcases hg.initial with hd | hd
        · exact Or.inl (List.mem_append_right _ hd)
        · exact Or.inr (Finset.mem_insert_of_mem hd)
      · intro x y hxy hx
        rcases Finset.mem_insert.mp hx with hfx | hx
        · apply Or.inl
          apply List.mem_append_left
          apply List.mem_reverse.mpr
          exact (mem_generated f G q (f y)).mpr ⟨x, y, hfx, hxy, rfl⟩
        · have hi := hg.images x y hxy hx
          simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or] at hi
          simp only [mark, List.mem_append, Finset.mem_insert, PendingImage]
          aesop
  | @scanReached x y todo hx =>
      have hxy : y ∈ G x := hg.scanValid x y List.mem_cons_self
      refine ⟨hg.sound, ?_, hscan, hemit, hg.counter, ?_, ?_, hg.origins, hg.initial, ?_⟩
      · intro z hz
        simp only [List.mem_cons, Task.visit.injEq, reduceCtorEq, false_or] at hz
        rcases hz with rfl | hz
        · exact (hg.sound x hx).tail hxy
        · exact hg.visitSound z (List.mem_cons_of_mem _ hz)
      · have hr := hg.root
        simp only [List.mem_cons, reduceCtorEq, false_or] at hr
        aesop
      · intro u hu v huv
        have he := hg.edges u hu v huv
        simp only [List.mem_cons, reduceCtorEq, false_or, Task.scan.injEq] at he
        aesop
      · intro u v huv hu
        have hi := hg.images u v huv hu
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.scan.injEq] at hi
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.emit.injEq]
        aesop
  | @scanUnreached x y todo hx =>
      have hxy : y ∈ G x := hg.scanValid x y List.mem_cons_self
      refine ⟨hg.sound, ?_, hscan, hemit, hg.counter, ?_, ?_, hg.origins, hg.initial, ?_⟩
      · intro z hz
        have ht : Task.visit z ∈ todo := by simpa using hz
        exact hg.visitSound z (List.mem_cons_of_mem _ ht)
      · have hr := hg.root
        simpa using hr
      · intro u hu v huv
        have he := hg.edges u hu v huv
        simp only [List.mem_cons, reduceCtorEq, false_or, Task.scan.injEq] at he
        simp only [List.mem_cons, reduceCtorEq, false_or]
        aesop
      · intro u v huv hu
        have hi := hg.images u v huv hu
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.scan.injEq] at hi
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.emit.injEq]
        aesop
  | @emitReached x y todo hx =>
      have hxy : y ∈ G x := hg.emitValid x y List.mem_cons_self
      refine ⟨hg.sound, ?_, hscan, hemit, hg.counter, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun z hz => hg.visitSound z (List.mem_cons_of_mem _ hz)
      · simpa [push] using hg.root
      · intro u hu v huv
        simpa [push] using hg.edges u hu v huv
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inr ⟨x, y, hxy, hg.sound (f x) hx, rfl⟩
        · exact hg.origins t ht
      · rcases hg.initial with hd | hd
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact Or.inr hd
      · intro u v huv hu
        have hi := hg.images u v huv hu
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.emit.injEq] at hi
        simp only [push, List.mem_cons, PendingImage]
        aesop
  | @emitUnreached x y todo hx =>
      refine ⟨hg.sound, ?_, hscan, hemit, hg.counter, ?_, ?_, hg.origins, hg.initial, ?_⟩
      · exact fun z hz => hg.visitSound z (List.mem_cons_of_mem _ hz)
      · simpa [push] using hg.root
      · intro u hu v huv
        simpa [push] using hg.edges u hu v huv
      · intro u v huv hu
        have hi := hg.images u v huv hu
        simp only [PendingImage, List.mem_cons, reduceCtorEq, false_or,
          Task.emit.injEq] at hi
        simp only [PendingImage]
        aesop

theorem Good.execution {f : Q → Q} {E : Finset Q} {G : Adjacency Q} {e d : Q}
    {r s : Row Q} {todo rest : List (Task Q)}
    (hg : Good f E G e d r todo) (h : Execution f E G r todo s rest) :
    Good f E G e d s rest := by
  induction h with
  | refl => exact hg
  | tail _ hs ih => exact (ih hg).step hs

theorem Execution.trans {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s t : Row Q} {todo rest final : List (Task Q)}
    (h₁ : Execution f E G r todo s rest) (h₂ : Execution f E G s rest t final) :
    Execution f E G r todo t final := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact .tail (ih h₁) hs

def taskWeight : Task Q → ℕ
  | .scan _ _ => 3
  | _ => 1

def workWeight (todo : List (Task Q)) : ℕ := (todo.map taskWeight).sum

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem workWeight_nil : workWeight ([] : List (Task Q)) = 0 := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem workWeight_cons (t : Task Q) (todo : List (Task Q)) :
    workWeight (t :: todo) = taskWeight t + workWeight todo := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem workWeight_append (left right : List (Task Q)) :
    workWeight (left ++ right) = workWeight left + workWeight right := by
  simp [workWeight]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem workWeight_visits (xs : List Q) :
    workWeight (xs.map Task.visit) = xs.length := by
  simp [workWeight, List.map_map, taskWeight, Function.comp_def]

def remaining (G : Adjacency Q) (r : Row Q) : ℕ :=
  ∑ q ∈ (Finset.univ \ r.reached), ((G q).length + 1)

def potential (G : Adjacency Q) (r : Row Q) (todo : List (Task Q)) : ℕ :=
  remaining G r + workWeight todo

theorem remaining_mark {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r : Row Q} {q : Q} (hq : q ∉ r.reached) :
    remaining G (mark f E G q r) + ((G q).length + 1) = remaining G r := by
  change (∑ x ∈ ((Finset.univ : Finset Q) \ insert q r.reached), ((G x).length + 1)) +
    ((G q).length + 1) = _
  rw [Finset.sdiff_insert]
  exact Finset.sum_erase_add _ _ (by simp [hq])

/-- Every executed instruction strictly decreases a finite, explicit potential. -/
theorem Step.potential_decreases {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    potential G s rest + 1 ≤ potential G r todo := by
  cases h with
  | seen => simp [potential, taskWeight]
  | visit hq =>
      have hm := remaining_mark (f := f) (E := E) (G := G) hq
      simp only [potential, workWeight_append, workWeight_visits, workWeight_cons,
        taskWeight]
      omega
  | scanReached => simp [potential, taskWeight]; omega
  | scanUnreached => simp [potential, taskWeight]
  | emitReached => simp [potential, remaining, push, taskWeight]
  | emitUnreached => simp [potential, taskWeight]

theorem step_exists (f : Q → Q) (E : Finset Q) (G : Adjacency Q)
    (r : Row Q) (task : Task Q) (todo : List (Task Q)) :
    ∃ s rest, Step f E G r (task :: todo) s rest := by
  cases task with
  | visit q =>
      by_cases hq : q ∈ r.reached
      · exact ⟨r, todo, .seen hq⟩
      · exact ⟨_, _, .visit hq⟩
  | scan x y =>
      by_cases hx : x ∈ r.reached
      · exact ⟨_, _, .scanReached hx⟩
      · exact ⟨_, _, .scanUnreached hx⟩
  | emit x y =>
      by_cases hx : f x ∈ r.reached
      · exact ⟨_, _, .emitReached hx⟩
      · exact ⟨_, _, .emitUnreached hx⟩

/-- Completion of every finite task stack is constructed from its actual steps. -/
theorem exists_completion (f : Q → Q) (E : Finset Q) (G : Adjacency Q)
    (r : Row Q) (todo : List (Task Q)) : ∃ s, Execution f E G r todo s [] := by
  suffices all : ∀ n (r : Row Q) todo, potential G r todo = n →
      ∃ s, Execution f E G r todo s [] by
    exact all _ r todo rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro r todo hn
      cases todo with
      | nil => exact ⟨r, .refl r []⟩
      | cons task todo =>
          obtain ⟨s, rest, hs⟩ := step_exists f E G r task todo
          have hlt : potential G s rest < n := by
            have hd := hs.potential_decreases
            omega
          obtain ⟨t, ht⟩ := ih _ hlt s rest rfl
          exact ⟨t, (Execution.tail (.refl r _) hs).trans ht⟩

omit [Fintype Q] in
theorem Good.reached_iff {f : Q → Q} {E : Finset Q} {G : Adjacency Q} {e d : Q}
    {r : Row Q} (hg : Good f E G e d r []) (q : Q) :
    q ∈ r.reached ↔ Path (graph G) e q := by
  constructor
  · exact hg.sound q
  · intro hp
    have he : e ∈ r.reached := by simpa using hg.root
    have hc : Closed (graph G) r.reached := by
      intro x hx y hxy
      simpa using hg.edges x hx y hxy
    exact closed_path hc he hp

def initialRow (E : Finset Q) (d : Q) : Row Q := ⟨∅, [d], E.card⟩

omit [Fintype Q] in
theorem initial_good (f : Q → Q) (E : Finset Q) (e d : Q) :
    Good f E (fun _ => []) e d (initialRow E d) [.visit e] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initialRow]
  · intro q hq
    have hqe : q = e := by simpa using hq
    subst q
    exact .refl
  · simp
  · simp
  · simp [initialRow]
  · exact Or.inr List.mem_cons_self
  · simp [initialRow]
  · intro t ht
    exact Or.inl (by simpa [initialRow] using ht)
  · exact Or.inl List.mem_cons_self
  · simp [initialRow]

/-- The stack at the start of a complete singular-letter refresh. -/
def refreshTasks (e : Q) (pairs : List (Q × Q)) : List (Task Q) :=
  Task.visit e :: pairs.map (fun p => Task.scan p.1 p.2)

omit [Fintype Q] in
/-- Old settled data remain valid when the returned edge occurrences are
installed, with exactly the new pair scans as the outstanding obligations. -/
theorem refresh_good {f : Q → Q} {E : Finset Q} {G H : Adjacency Q} {e d : Q}
    {r : Row Q} (hg : Good f E G e d r []) (pairs : List (Q × Q))
    (hnew : ∀ x y, y ∈ H x ↔ y ∈ G x ∨ (x,y) ∈ pairs) :
    Good f E H e d r (refreshTasks e pairs) := by
  have hGH : GraphExtends (graph G) (graph H) :=
    fun x y hxy => (hnew x y).mpr (Or.inl hxy)
  have hpairs : ∀ x y, (x,y) ∈ pairs → Task.scan x y ∈ refreshTasks e pairs := by
    intro x y hxy
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,y), hxy, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, hg.counter, ?_, ?_, ?_, hg.initial, ?_⟩
  · exact fun q hq => path_of_graphExtends hGH (hg.sound q hq)
  · intro q hq
    have hqe : q = e := by simpa [refreshTasks] using hq
    subst q
    exact .refl
  · intro x y hxy
    have hp : (x,y) ∈ pairs := by simpa [refreshTasks, Prod.ext_iff] using hxy
    exact (hnew x y).mpr (Or.inr hp)
  · simp [refreshTasks]
  · exact Or.inr List.mem_cons_self
  · intro x hx y hxy
    rcases (hnew x y).mp hxy with hold | hp
    · exact Or.inl (by simpa using hg.edges x hx y hold)
    · exact Or.inr (Or.inr (hpairs x y hp))
  · intro t ht
    rcases hg.origins t ht with hd | ⟨x,y,hxy,hp,hfy⟩
    · exact Or.inl hd
    · exact Or.inr ⟨x,y,hGH x y hxy,path_of_graphExtends hGH hp,hfy⟩
  · intro x y hxy hx
    rcases (hnew x y).mp hxy with hold | hp
    · have hi := hg.images x y hold hx
      have hi' : f y ∈ r.ready ∨ f y ∈ r.reached := by
        simpa [PendingImage] using hi
      exact hi'.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (hpairs x y hp)))

/-- Every refresh terminates with exact reachability and the maintained
counter/provenance/coverage assertions. -/
theorem refresh_correct {f : Q → Q} {E : Finset Q} {G H : Adjacency Q} {e d : Q}
    {r : Row Q} (hg : Good f E G e d r []) (pairs : List (Q × Q))
    (hnew : ∀ x y, y ∈ H x ↔ y ∈ G x ∨ (x,y) ∈ pairs) :
    ∃ s, Execution f E H r (refreshTasks e pairs) s [] ∧
      Good f E H e d s [] ∧ (∀ q, q ∈ s.reached ↔ Path (graph H) e q) := by
  obtain ⟨s, hs⟩ := exists_completion f E H r (refreshTasks e pairs)
  have hgood := (refresh_good hg pairs hnew).execution hs
  exact ⟨s, hs, hgood, hgood.reached_iff⟩

end
end SchedulerImplementation
end CompleteReachability
