import Std

/-!
# Indexed storage for the SCC search

The imported SCC proof uses finite maps and sets to describe its state.  For
vertices `Fin n`, the two search tables are represented by fixed-size arrays:
an optional live-stack index and a dead flag.  The lemmas below prove that
their reads, writes, and erasures have the same meaning as the map operations.
Consequently the RAM model uses addressed array operations, with no assumption
about hash-table running time.  As elsewhere in this project, the cost model
describes the RAM implementation, not evaluation of Lean's persistent values.
-/

namespace CompleteReachability.SCCMemory

variable {n : Nat}

def SetRep (bits : Vector Bool n) (set : Std.HashSet (Fin n)) : Prop :=
  ∀ q : Fin n, bits[q.val] = set.contains q

def MapRep (slots : Vector (Option Nat) n) (map : Std.HashMap (Fin n) Nat) : Prop :=
  ∀ q : Fin n, slots[q.val] = map[q]?

theorem empty_set : SetRep (Vector.replicate n false) (∅ : Std.HashSet (Fin n)) := by
  intro q
  simp

theorem empty_map : MapRep (Vector.replicate n none) (∅ : Std.HashMap (Fin n) Nat) := by
  intro q
  simp

theorem SetRep.insert {bits : Vector Bool n} {set : Std.HashSet (Fin n)}
    (h : SetRep bits set) (q : Fin n) :
    SetRep (bits.set q.val true) (set.insert q) := by
  intro x
  by_cases hx : q = x
  · subst x; simp
  · have hv : q.val ≠ x.val := fun he => hx (Fin.ext he)
    simp [hv, hx, h x]

theorem SetRep.erase {bits : Vector Bool n} {set : Std.HashSet (Fin n)}
    (h : SetRep bits set) (q : Fin n) :
    SetRep (bits.set q.val false) (set.erase q) := by
  intro x
  by_cases hx : q = x
  · subst x; simp
  · have hv : q.val ≠ x.val := fun he => hx (Fin.ext he)
    simp [hv, hx, h x]

theorem MapRep.insert {slots : Vector (Option Nat) n} {map : Std.HashMap (Fin n) Nat}
    (h : MapRep slots map) (q : Fin n) (value : Nat) :
    MapRep (slots.set q.val (some value)) (map.insert q value) := by
  intro x
  by_cases hx : q = x
  · subst x; simp
  · have hv : q.val ≠ x.val := fun he => hx (Fin.ext he)
    simp [Std.HashMap.getElem?_insert, hv, hx, h x]

theorem MapRep.erase {slots : Vector (Option Nat) n} {map : Std.HashMap (Fin n) Nat}
    (h : MapRep slots map) (q : Fin n) :
    MapRep (slots.set q.val none) (map.erase q) := by
  intro x
  by_cases hx : q = x
  · subst x; simp
  · have hv : q.val ≠ x.val := fun he => hx (Fin.ext he)
    simp [Std.HashMap.getElem?_erase, hv, hx, h x]

theorem MapRep.contains {slots : Vector (Option Nat) n} {map : Std.HashMap (Fin n) Nat}
    (h : MapRep slots map) (q : Fin n) :
    slots[q.val].isSome = map.contains q := by
  rw [h q, Std.HashMap.isSome_getElem?_eq_contains]

theorem MapRep.getD {slots : Vector (Option Nat) n} {map : Std.HashMap (Fin n) Nat}
    (h : MapRep slots map) (q : Fin n) (fallback : Nat) :
    slots[q.val].getD fallback = map.getD q fallback := by
  rw [h q, Std.HashMap.getD_eq_getD_getElem?]

structure Tables (n : Nat) where
  live : Vector (Option Nat) n
  dead : Vector Bool n

structure Model (n : Nat) where
  live : Std.HashMap (Fin n) Nat
  dead : Std.HashSet (Fin n)

def Represents (tables : Tables n) (model : Model n) : Prop :=
  MapRep tables.live model.live ∧ SetRep tables.dead model.dead

def initial : Tables n := ⟨Vector.replicate n none, Vector.replicate n false⟩

def initialModel : Model n := ⟨∅, ∅⟩

theorem initial_represents : Represents (initial : Tables n) initialModel :=
  ⟨empty_map, empty_set⟩

/-- The table mutations used by PUSH and by the closing-POP flush loop. -/
inductive Mutation (n : Nat) where
  | enter (q : Fin n) (position : Nat)
  | retire (q : Fin n)

def applyTable (op : Mutation n) (tables : Tables n) : Tables n :=
  match op with
  | .enter q position => ⟨tables.live.set q.val (some position), tables.dead⟩
  | .retire q => ⟨tables.live.set q.val none, tables.dead.set q.val true⟩

def applyModel (op : Mutation n) (model : Model n) : Model n :=
  match op with
  | .enter q position => ⟨model.live.insert q position, model.dead⟩
  | .retire q => ⟨model.live.erase q, model.dead.insert q⟩

theorem Represents.step {tables : Tables n} {model : Model n}
    (h : Represents tables model) (op : Mutation n) :
    Represents (applyTable op tables) (applyModel op model) := by
  cases op with
  | enter q position => exact ⟨h.1.insert q position, h.2⟩
  | retire q => exact ⟨h.1.erase q, h.2.insert q⟩

/-- Two word writes suffice: index and validity on entry, validity and dead
flag on retirement.  The counter is accumulated by the actual mutation loop. -/
def execute : List (Mutation n) → Tables n → Tables n × Nat
  | [], tables => (tables, 0)
  | op :: rest, tables =>
      let result := execute rest (applyTable op tables)
      (result.1, result.2 + 2)

def executeModel : List (Mutation n) → Model n → Model n
  | [], model => model
  | op :: rest, model => executeModel rest (applyModel op model)

theorem execute_represents (ops : List (Mutation n)) {tables : Tables n} {model : Model n}
    (h : Represents tables model) :
    Represents (execute ops tables).1 (executeModel ops model) := by
  induction ops generalizing tables model with
  | nil => exact h
  | cons op rest ih => exact ih (h.step op)

theorem execute_work (ops : List (Mutation n)) (tables : Tables n) :
    (execute ops tables).2 = 2 * ops.length := by
  induction ops generalizing tables with
  | nil => rfl
  | cons op rest ih => simp [execute, ih, Nat.mul_add, Nat.add_comm]

/-- One index word, one validity word, and one dead flag per vertex. -/
def tableWords (n : Nat) : Nat := 3 * n

end CompleteReachability.SCCMemory
