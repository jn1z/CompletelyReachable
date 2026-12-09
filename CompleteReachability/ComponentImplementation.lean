import CompleteReachability.GraphBounds

/-!
# The orbit graph maintained by Algorithm 1

This file specifies the actual insertion/omission rule for K. Its condensation
property is derived from sink-source insertions, rather than assumed after an
update. In particular, every component that changes in an insertion is a sink
afterward. This is the fact used by the sparse routine to retain outgoing edges
of unchanged nonsink classes.
-/

namespace CompleteReachability.ComponentMaintenance

universe u
variable {Q : Type u}

def insertEdge (G : Graph Q) (s t : Q) : Graph Q :=
  fun x y => G x y ∨ (x = s ∧ y = t)

theorem insert_extends (G : Graph Q) (s t : Q) : GraphExtends G (insertEdge G s t) :=
  fun _ _ h => Or.inl h

theorem inserted_edge (G : Graph Q) (s t : Q) : insertEdge G s t s t :=
  Or.inr ⟨rfl, rfl⟩

/-- A path using one newly inserted edge has old prefixes and suffixes.
Repeated occurrences of that new edge can be removed from the path. -/
theorem path_insert_iff {G : Graph Q} {s t x y : Q} :
    Path (insertEdge G s t) x y ↔ Path G x y ∨ (Path G x s ∧ Path G t y) := by
  constructor
  · intro hp
    induction hp with
    | refl => exact Or.inl .refl
    | @tail y z hxy hyz ih =>
        rcases hyz with hold | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨hxs, hty⟩
          · exact Or.inl (h.tail hold)
          · exact Or.inr ⟨hxs, hty.tail hold⟩
        · rcases ih with h | ⟨hxs, _⟩
          · exact Or.inr ⟨h, .refl⟩
          · exact Or.inr ⟨hxs, .refl⟩
  · rintro (h | ⟨hxs, hty⟩)
    · exact path_of_graphExtends (insert_extends G s t) h
    · exact (path_of_graphExtends (insert_extends G s t) hxs).trans
        ((path_of_edge (inserted_edge G s t)).trans
          (path_of_graphExtends (insert_extends G s t) hty))

theorem redundant_edge_paths {G : Graph Q} {s t : Q} (hst : Path G s t)
    (x y : Q) : Path (insertEdge G s t) x y ↔ Path G x y := by
  rw [path_insert_iff]
  constructor
  · rintro (h | ⟨hxs, hty⟩)
    · exact h
    · exact hxs.trans (hst.trans hty)
  · exact Or.inl

/-- In the condensation, all vertices reachable from one component form a
chain. This is the useful invariant of a graph whose insertions leave sinks. -/
def LinearReach (G : Graph Q) : Prop :=
  ∀ x y z, Path G x y → Path G x z → Path G y z ∨ Path G z y

theorem path_empty_iff {x y : Q} : Path (fun _ _ : Q => False) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h _ => exact False.elim h
  · rintro rfl
    exact .refl

theorem empty_linear : LinearReach (fun _ _ : Q => False) := by
  intro x y z hxy hxz
  exact Or.inl (path_empty_iff.mpr ((path_empty_iff.mp hxy).symm.trans (path_empty_iff.mp hxz)))

variable [Fintype Q]

theorem sink_source_returns {G : Graph Q} {s y : Q}
    (hs : Sink G (component G s)) (hsy : Path G s y) : Path G y s := by
  exact (mem_component.mp (closed_path hs.2.1 (mem_component_self G s) hsy)).2

theorem all_branches_reach_sink {G : Graph Q} {x s y : Q}
    (hlinear : LinearReach G) (hs : Sink G (component G s))
    (hxs : Path G x s) (hxy : Path G x y) : Path G y s := by
  rcases hlinear x y s hxy hxs with hys | hsy
  · exact hys
  · exact sink_source_returns hs hsy

theorem insert_linear {G : Graph Q} {s t : Q}
    (hlinear : LinearReach G) (hs : Sink G (component G s)) :
    LinearReach (insertEdge G s t) := by
  intro x y z hxy hxz
  rcases path_insert_iff.mp hxy with hxy | ⟨hxs, hty⟩
  · rcases path_insert_iff.mp hxz with hxz | ⟨hxs, htz⟩
    · rcases hlinear x y z hxy hxz with hyz | hzy
      · exact Or.inl (path_of_graphExtends (insert_extends G s t) hyz)
      · exact Or.inr (path_of_graphExtends (insert_extends G s t) hzy)
    · exact Or.inl (path_insert_iff.mpr (Or.inr
        ⟨all_branches_reach_sink hlinear hs hxs hxy, htz⟩))
  · rcases path_insert_iff.mp hxz with hxz | ⟨_, htz⟩
    · exact Or.inr (path_insert_iff.mpr (Or.inr
        ⟨all_branches_reach_sink hlinear hs hxs hxz, hty⟩))
    · rcases hlinear t y z hty htz with hyz | hzy
      · exact Or.inl (path_of_graphExtends (insert_extends G s t) hyz)
      · exact Or.inr (path_of_graphExtends (insert_extends G s t) hzy)

theorem sink_component_of_returns {G : Graph Q} {s : Q}
    (hreturn : ∀ y, Path G s y → Path G y s) : Sink G (component G s) := by
  apply (sink_component_iff_closed G s).mpr
  intro x hx y hxy
  have hsy := (mem_component.mp hx).1.tail hxy
  exact mem_component.mpr ⟨hsy, hreturn y hsy⟩

/-- If the new edge closes a path, its entire new SCC is a sink. -/
theorem inserted_source_sink {G : Graph Q} {s t : Q}
    (hlinear : LinearReach G) (hs : Sink G (component G s))
    (hts : Path G t s) : Sink (insertEdge G s t) (component (insertEdge G s t) s) := by
  apply sink_component_of_returns
  intro y hsy
  rcases path_insert_iff.mp hsy with hold | ⟨_, hty⟩
  · exact path_of_graphExtends (insert_extends G s t) (sink_source_returns hs hold)
  · exact path_of_graphExtends (insert_extends G s t)
      (all_branches_reach_sink hlinear hs hts hty)

/-- If every new edge on a cycle lies in a new sink, every nonsink component
is an unchanged old component. The proof inspects actual paths. -/
theorem nonsink_components_unchanged {G H : Graph Q}
    (hle : GraphExtends G H)
    (hcycle : ∀ x y, H x y → ¬ G x y → Path H y x → Sink H (component H x))
    {q : Q} (hq : ¬ Sink H (component H q)) : component H q = component G q := by
  have oldPath : ∀ {x y}, ¬ Sink H (component H x) →
      Path H x y → Path H y x → Path G x y := by
    intro x y hx hp hback
    apply path_of_return_edges _ hp hback
    intro a b hxa hab hbx
    classical
    by_contra hn
    have hsink := hcycle a b hab hn (hbx.trans hxa)
    have heq := component_eq_of_mutual hxa ((path_of_edge hab).trans hbx)
    exact hx (heq.symm ▸ hsink)
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨hqy, hyq⟩ := mem_component.mp hy
    have hyN : ¬ Sink H (component H y) := by
      rw [← component_eq_of_mutual hqy hyq]
      exact hq
    exact mem_component.mpr ⟨oldPath hq hqy hyq, oldPath hyN hyq hqy⟩
  · exact component_subset_of_graphExtends hle q


/-- Every nonsink SCC after an update is an unchanged old SCC. -/
theorem nonsink_component_unchanged {G : Graph Q} {s t x : Q}
    (hlinear : LinearReach G) (hs : Sink G (component G s))
    (hnonsink : ¬ Sink (insertEdge G s t) (component (insertEdge G s t) x)) :
    component (insertEdge G s t) x = component G x := by
  apply nonsink_components_unchanged (insert_extends G s t) _ hnonsink
  intro a b hab hn hreturn
  rcases hab with hold | ⟨rfl, rfl⟩
  · exact False.elim (hn hold)
  · apply inserted_source_sink hlinear hs
    rcases path_insert_iff.mp hreturn with h | ⟨h, _⟩ <;> exact h

variable [DecidableEq Q]

/-- Algorithm 1 omits an edge only if both endpoints already share an SCC. -/
noncomputable def updateQuotient (G : Graph Q) (s t : Q) : Graph Q := by
  classical
  exact if component G s = component G t then G else insertEdge G s t

theorem updateQuotient_paths (G : Graph Q) (s t x y : Q) :
    Path (updateQuotient G s t) x y ↔ Path (insertEdge G s t) x y := by
  classical
  by_cases h : component G s = component G t
  · have ht : t ∈ component G s := h.symm ▸ mem_component_self G t
    simpa only [updateQuotient, ite_eq_left h] using
      (redundant_edge_paths (mem_component.mp ht).1 x y).symm
  · simp only [updateQuotient, ite_eq_right h]

theorem updateQuotient_linear {G : Graph Q} {s t : Q}
    (hlinear : LinearReach G) (hs : Sink G (component G s)) :
    LinearReach (updateQuotient G s t) := by
  simpa only [LinearReach, updateQuotient_paths] using insert_linear hlinear hs

/-- The actual projected graph insertion rule, starting from no edges. -/
inductive QuotientRun : Graph Q → Prop
  | start : QuotientRun (fun _ _ => False)
  | update {G : Graph Q} (previous : QuotientRun G) (s t : Q)
      (source_sink : Sink G (component G s)) :
      QuotientRun (updateQuotient G s t)

theorem QuotientRun.linear {G : Graph Q} (hrun : QuotientRun G) : LinearReach G := by
  induction hrun with
  | start => exact empty_linear
  | update previous s t hs ih => exact updateQuotient_linear ih hs

end CompleteReachability.ComponentMaintenance
