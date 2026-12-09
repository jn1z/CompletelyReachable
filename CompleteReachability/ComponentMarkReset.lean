import CompleteReachability.ComponentOutgoing

namespace CompleteReachability.ComponentMaintenance.Outgoing

universe u v w
variable {Key : Type u} {Target : Type v} {Label : Type w} [DecidableEq Key]

/-- The final pair scan clears the mark at each returned source. -/
def clearMarks : Finset Key → List (Key × Target) → Finset Key
  | marked, [] => marked
  | marked, pair :: rest => clearMarks (marked.erase pair.1) rest

theorem mem_clearMarks (marked : Finset Key) (pairs : List (Key × Target)) (u : Key) :
    u ∈ clearMarks marked pairs ↔ u ∈ marked ∧ ∀ pair ∈ pairs, pair.1 ≠ u := by
  induction pairs generalizing marked with
  | nil => simp [clearMarks]
  | cons pair rest ih =>
      rw [clearMarks, ih]
      simp only [Finset.mem_erase, List.forall_mem_cons]
      constructor
      · rintro ⟨⟨hne, hm⟩, hr⟩
        exact ⟨hm, Ne.symm hne, hr⟩
      · rintro ⟨hm, hne, hr⟩
        exact ⟨⟨Ne.symm hne, hm⟩, hr⟩

theorem clearMarks_finished {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed : Key × Target} {state : State Key Target}
    (h : Invariant out act labels seed state) : clearMarks state.marked state.pairs = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  have hmem := (mem_clearMarks state.marked state.pairs u).mp hu
  obtain ⟨z, hz⟩ := (h.marked_pairs u).mp hmem.1
  exact hmem.2 (u, z) hz rfl

/-- Every completed Outgoing call leaves no marks after Algorithm 1's pair
installation scan, so the next call again starts with an empty marked set. -/
theorem Run.marks_cleared {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed : Key × Target} {final : State Key Target} {visits pops : ℕ}
    (run : Run out act labels ⟨∅, [seed], []⟩ final visits pops) :
    clearMarks final.marked final.pairs = ∅ :=
  clearMarks_finished (run.invariant (invariant_start out act labels seed))

end CompleteReachability.ComponentMaintenance.Outgoing
