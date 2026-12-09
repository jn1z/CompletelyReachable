import CompleteReachability.SchedulerImplementation
import Mathlib.Data.List.DropRight

/-!
# Ready-head pruning and the complete snapshot scan

This file refines Algorithm 2's destructive head loop and its last-candidate
selection. The graph is fixed during a complete pass, and rows for distinct
letters are independent. All reachability and coverage assumptions below are
discharged for actual refreshes by `refresh_correct` and `snapshot_correct`.
-/

namespace CompleteReachability
namespace SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} [Fintype Q] [DecidableEq Q]

def pruneReached (R : Finset Q) : List Q → List Q
  | [] => []
  | q :: rest => if q ∈ R then pruneReached R rest else q :: rest

def popCount (R : Finset Q) : List Q → ℕ
  | [] => 0
  | q :: rest => if q ∈ R then popCount R rest + 1 else 0

omit [Fintype Q] in
/-- Pruning deletes exactly the reached prefix, and charges its length. -/
theorem prune_spec (R : Finset Q) (xs : List Q) :
    pruneReached R xs = xs.dropWhile (fun q => decide (q ∈ R)) ∧
      popCount R xs = (xs.takeWhile (fun q => decide (q ∈ R))).length := by
  induction xs with
  | nil => simp [pruneReached, popCount]
  | cons q xs ih =>
      by_cases hq : q ∈ R <;>
        simp [pruneReached, popCount, hq, ih.1, ih.2]

omit [Fintype Q] in
theorem prune_mem {R : Finset Q} {xs : List Q} {q : Q}
    (hq : q ∈ pruneReached R xs) : q ∈ xs := by
  rw [(prune_spec R xs).1] at hq
  exact (List.dropWhile_sublist _).subset hq

omit [Fintype Q] in
theorem prune_coverage {R : Finset Q} {xs : List Q} {q : Q}
    (hq : q ∈ xs) : q ∈ pruneReached R xs ∨ q ∈ R := by
  have hsplit : q ∈ xs.takeWhile (fun q => decide (q ∈ R)) ++
      xs.dropWhile (fun q => decide (q ∈ R)) := by simpa using hq
  rcases List.mem_append.mp hsplit with hp | hs
  · exact Or.inr (by simpa using List.mem_takeWhile_imp hp)
  · exact Or.inl (by simpa [(prune_spec R xs).1] using hs)

omit [Fintype Q] in
theorem prune_head_unreached {R : Finset Q} {xs : List Q} {q : Q}
    (hq : (pruneReached R xs).head? = some q) : q ∉ R := by
  have h := List.head?_dropWhile_not (fun q => decide (q ∈ R)) xs
  simpa [← (prune_spec R xs).1, hq] using h

omit [Fintype Q] in
/-- The number charged to the loop is exactly the number of removed entries. -/
theorem pop_accounting (R : Finset Q) (xs : List Q) :
    (pruneReached R xs).length + popCount R xs = xs.length := by
  have h := congrArg List.length
    (List.takeWhile_append_dropWhile (p := fun q => decide (q ∈ R)) (l := xs))
  simpa only [(prune_spec R xs).1, (prune_spec R xs).2, List.length_append,
    Nat.add_comm] using h

def pruneRow (r : Row Q) : Row Q :=
  ⟨r.reached, pruneReached r.reached r.ready, r.missing⟩

omit [Fintype Q] in
theorem pruneReached_idem (R : Finset Q) (xs : List Q) :
    pruneReached R (pruneReached R xs) = pruneReached R xs := by
  simp only [(prune_spec R _).1, List.dropWhile_idempotent]

omit [Fintype Q] in
theorem popCount_pruned (R : Finset Q) (xs : List Q) :
    popCount R (pruneReached R xs) = 0 := by
  have h := pop_accounting R (pruneReached R xs)
  rw [pruneReached_idem] at h
  omega

omit [Fintype Q] in
@[simp] theorem pruneRow_idem (r : Row Q) : pruneRow (pruneRow r) = pruneRow r := by
  simp [pruneRow, pruneReached_idem]

omit [Fintype Q] in
theorem Good.prune {f : Q → Q} {E : Finset Q} {G : Adjacency Q} {e d : Q}
    {r : Row Q} (hg : Good f E G e d r []) : Good f E G e d (pruneRow r) [] := by
  refine ⟨hg.sound, hg.visitSound, hg.scanValid, hg.emitValid, hg.counter,
    hg.root, hg.edges, ?_, ?_, ?_⟩
  · exact fun q hq => hg.origins q (prune_mem hq)
  · rcases hg.initial with hd | hd
    · exact prune_coverage hd
    · exact Or.inr hd
  · intro x y hxy hx
    have hi : f y ∈ r.ready ∨ f y ∈ r.reached := by
      simpa [PendingImage] using hg.images x y hxy hx
    rcases hi with ht | ht
    · rcases prune_coverage ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inl ht)

omit [Fintype Q] in
theorem Good.missing_zero_iff {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {e d : Q} {r : Row Q} {todo : List (Task Q)} (hg : Good f E G e d r todo) :
    r.missing = 0 ↔ E ⊆ r.reached := by
  rw [hg.counter, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

theorem Good.reached_eq_component {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {e d : Q} {r : Row Q} (hg : Good f E G e d r [])
    (hsink : Sink (graph G) (component (graph G) e)) :
    r.reached = component (graph G) e := by
  ext q
  exact (hg.reached_iff q).trans (sink_path_iff_mem hsink (mem_component_self _ _))

/-- This is the actual constant-time test after the reached heads were popped. -/
def chooseTarget (r : Row Q) (sinkFlag : Bool) : Option Q :=
  if r.missing = 0 ∧ sinkFlag = true then r.ready.head? else none

variable {Alphabet : Type v}

theorem chosen_is_eligible {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {a : Alphabet} {r : Row Q} {flag : Bool} {t : Q}
    (ha : (excluded A a).Nonempty)
    (hg : Good (A.step a) (excluded A a) G (pick a) (dup a) r [])
    (hflag : flag = true ↔ Sink (graph G) (component (graph G) (pick a)))
    (hchosen : chooseTarget (pruneRow r) flag = some t) :
    ∃ s, DraftV30.Candidate A pick dup (graph G) s t a ∧
      DraftV30.Eligible A pick (graph G) s t a := by
  have htest : r.missing = 0 ∧ flag = true := by
    by_contra hn
    simp [chooseTarget, pruneRow, hn] at hchosen
  have hhead : (pruneReached r.reached r.ready).head? = some t := by
    simpa [chooseTarget, pruneRow, htest] using hchosen
  have hnot : t ∉ r.reached := prune_head_unreached hhead
  have hmem : t ∈ r.ready := prune_mem (List.mem_of_head? hhead)
  have hsink := hflag.mp htest.2
  have heq := hg.reached_eq_component hsink
  have hE : excluded A a ⊆ component (graph G) (pick a) :=
    heq ▸ (hg.missing_zero_iff.mp htest.1)
  have hext : t ∉ component (graph G) (pick a) := heq ▸ hnot
  rcases hg.origins t hmem with hd | ⟨x, y, hxy, hp, hfy⟩
  · subst t
    exact ⟨pick a, .initial a ha, mem_component_self _ _, hext, hE, hsink⟩
  · subst t
    exact ⟨A.step a x, .image hxy a ha,
      (sink_path_iff_mem hsink (mem_component_self _ _)).mp hp, hext, hE, hsink⟩

theorem eligible_implies_chosen {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {a : Alphabet} {r : Row Q} {flag : Bool} {s t : Q}
    (hg : Good (A.step a) (excluded A a) G (pick a) (dup a) r [])
    (hflag : flag = true ↔ Sink (graph G) (component (graph G) (pick a)))
    (hc : DraftV30.Candidate A pick dup (graph G) s t a)
    (he : DraftV30.Eligible A pick (graph G) s t a) :
    ∃ target, chooseTarget (pruneRow r) flag = some target := by
  have heq := hg.reached_eq_component he.sink
  have hnot : t ∉ r.reached := heq.symm ▸ he.external
  have hmem : t ∈ r.ready := by
    cases hc with
    | initial => exact hg.initial.resolve_right hnot
    | @image x y hxy a ha =>
        have hx : A.step a x ∈ r.reached := heq.symm ▸ he.source
        have hi : A.step a y ∈ r.ready ∨ A.step a y ∈ r.reached := by
          simpa [PendingImage] using hg.images x y hxy hx
        exact hi.resolve_right hnot
  have hpruned : t ∈ pruneReached r.reached r.ready :=
    (prune_coverage hmem).resolve_right hnot
  have hnonempty : pruneReached r.reached r.ready ≠ [] := by
    intro hh
    simp [hh] at hpruned
  have hzero : r.missing = 0 := hg.missing_zero_iff.mpr (heq.symm ▸ he.excluded_subset)
  have htrue : flag = true := hflag.mpr he.sink
  cases hlist : pruneReached r.reached r.ready with
  | nil => exact False.elim (hnonempty hlist)
  | cons q rest =>
      exact ⟨q, by simp [chooseTarget, pruneRow, hzero, htrue, hlist]⟩

theorem choose_none_iff {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {a : Alphabet} {r : Row Q} {flag : Bool}
    (ha : (excluded A a).Nonempty)
    (hg : Good (A.step a) (excluded A a) G (pick a) (dup a) r [])
    (hflag : flag = true ↔ Sink (graph G) (component (graph G) (pick a))) :
    chooseTarget (pruneRow r) flag = none ↔
      ∀ s t, DraftV30.Candidate A pick dup (graph G) s t a →
        ¬ DraftV30.Eligible A pick (graph G) s t a := by
  constructor
  · intro hn s t hc he
    obtain ⟨target, ht⟩ := eligible_implies_chosen hg hflag hc he
    rw [hn] at ht
    cases ht
  · intro h
    cases hc : chooseTarget (pruneRow r) flag with
    | none => rfl
    | some t =>
        obtain ⟨s, hs, he⟩ := chosen_is_eligible ha hg hflag hc
        exact False.elim (h s t hs he)

/-- Scanning the complete letter list replaces the stored candidate whenever
a later letter offers one, exactly as the pseudocode does. -/
def lastSome {α : Type*} : List (Option α) → Option α
  | [] => none
  | x :: rest => match lastSome rest with
    | some y => some y
    | none => x

/-- The literal scan selects the first successful result in the reversed list. -/
theorem lastSome_eq_findSome_reverse {α : Type*} (xs : List (Option α)) :
    lastSome xs = xs.reverse.findSome? id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [lastSome, List.reverse_cons, List.findSome?_append,
        List.findSome?_singleton, ← ih, id_eq]
      cases lastSome xs <;> rfl

theorem lastSome_none_iff {α : Type*} (xs : List (Option α)) :
    lastSome xs = none ↔ ∀ x ∈ xs, x = none := by
  simp [lastSome_eq_findSome_reverse]

theorem lastSome_mem {α : Type*} {xs : List (Option α)} {q : α}
    (h : lastSome xs = some q) : some q ∈ xs := by
  obtain ⟨x, hx, heq⟩ := List.exists_of_findSome?_eq_some
    ((lastSome_eq_findSome_reverse xs).symm.trans h)
  exact (show x = some q from heq) ▸ (List.mem_reverse.mp hx)

def snapshotChoice (letters : List Alphabet) (rows : Alphabet → Row Q)
    (flags : Alphabet → Bool) : Option (Alphabet × Q) :=
  lastSome (letters.map (fun a => (chooseTarget (pruneRow (rows a)) (flags a)).map
    (fun t => (a, t))))

theorem snapshotChoice_sound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {letters : List Alphabet} {rows : Alphabet → Row Q}
    {flags : Alphabet → Bool} {a : Alphabet} {t : Q}
    (hletters : ∀ a, a ∈ letters ↔ (excluded A a).Nonempty)
    (hrows : ∀ a ∈ letters,
      Good (A.step a) (excluded A a) G (pick a) (dup a) (rows a) [])
    (hflags : ∀ a ∈ letters,
      flags a = true ↔ Sink (graph G) (component (graph G) (pick a)))
    (hchosen : snapshotChoice letters rows flags = some (a,t)) :
    ∃ s, DraftV30.Candidate A pick dup (graph G) s t a ∧
      DraftV30.Eligible A pick (graph G) s t a := by
  obtain ⟨b, hb, hmap⟩ := List.mem_map.mp (lastSome_mem hchosen)
  cases hc : chooseTarget (pruneRow (rows b)) (flags b) with
  | none => simp [hc] at hmap
  | some q =>
      have heq : b = a ∧ q = t := by simpa [hc] using hmap
      rcases heq with ⟨rfl, rfl⟩
      exact chosen_is_eligible ((hletters b).mp hb) (hrows b hb) (hflags b hb) hc

theorem snapshotChoice_none_iff {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {letters : List Alphabet} {rows : Alphabet → Row Q}
    {flags : Alphabet → Bool}
    (hletters : ∀ a, a ∈ letters ↔ (excluded A a).Nonempty)
    (hrows : ∀ a ∈ letters,
      Good (A.step a) (excluded A a) G (pick a) (dup a) (rows a) [])
    (hflags : ∀ a ∈ letters,
      flags a = true ↔ Sink (graph G) (component (graph G) (pick a))) :
    snapshotChoice letters rows flags = none ↔ DraftV30.Terminal A pick dup (graph G) := by
  constructor
  · intro hn s t a hc
    have ha : (excluded A a).Nonempty := by cases hc <;> assumption
    have hamem := (hletters a).mpr ha
    have hnone : chooseTarget (pruneRow (rows a)) (flags a) = none := by
      have hm := (lastSome_none_iff _).mp hn _
        (List.mem_map.mpr ⟨a, hamem, rfl⟩)
      simpa using hm
    exact (choose_none_iff ha (hrows a hamem) (hflags a hamem)).mp hnone s t hc
  · intro hterm
    apply (lastSome_none_iff _).mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hnone := (choose_none_iff ((hletters a).mp ha) (hrows a ha)
      (hflags a ha)).mpr (fun s t hc => hterm s t a hc)
    simp [hnone]

/-- A complete graph-fixed pass, using a separate persistent row for each
singular letter. The result list is a snapshot before the following graph update. -/
def SnapshotRefresh (A : Automaton Q Alphabet) (pick : Alphabet → Q)
    (G : Adjacency Q) (pairs : List (Q × Q)) (letters : List Alphabet)
    (before raw : Alphabet → Row Q) : Prop :=
  ∀ a ∈ letters, Execution (A.step a) (excluded A a) G (before a)
    (refreshTasks (pick a) pairs) (raw a) []

theorem snapshot_exists (A : Automaton Q Alphabet) (pick : Alphabet → Q)
    (G : Adjacency Q) (pairs : List (Q × Q)) (letters : List Alphabet)
    (before : Alphabet → Row Q) :
    ∃ raw, SnapshotRefresh A pick G pairs letters before raw := by
  have hall : ∀ a, ∃ r, Execution (A.step a) (excluded A a) G (before a)
      (refreshTasks (pick a) pairs) r [] :=
    fun a => exists_completion _ _ _ _ _
  choose raw hraw using hall
  exact ⟨raw, fun a _ => hraw a⟩

theorem snapshot_correct {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G H : Adjacency Q} {pairs : List (Q × Q)} {letters : List Alphabet}
    {before raw : Alphabet → Row Q}
    (hbefore : ∀ a ∈ letters,
      Good (A.step a) (excluded A a) G (pick a) (dup a) (before a) [])
    (hnew : ∀ x y, y ∈ H x ↔ y ∈ G x ∨ (x,y) ∈ pairs)
    (hpass : SnapshotRefresh A pick H pairs letters before raw) :
    ∀ a ∈ letters,
      Good (A.step a) (excluded A a) H (pick a) (dup a) (raw a) [] ∧
      Good (A.step a) (excluded A a) H (pick a) (dup a) (pruneRow (raw a)) [] := by
  intro a ha
  have h := (refresh_good (hbefore a ha) pairs hnew).execution (hpass a ha)
  exact ⟨h, h.prune⟩

end
end SchedulerImplementation
end CompleteReachability
