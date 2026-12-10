import CompleteReachability.ClosureImplementationSearchPending
import CompleteReachability.ClosureImplementationParent

namespace CompleteReachability.ClosureImplementation.PendingSearch

universe u
variable {Q : Type u} [DecidableEq Q]

/-- Replay of the literal Parent[w] := u writes, in discovery order. -/
def applyLinks : (Q → Q) → List (Q × Q) → Q → Q
  | p, [] => p
  | p, (u, w) :: rest => applyLinks (Function.update p w u) rest

inductive Writes : (Q → Q) → List (Q × Q) → (Q → Q) → Prop
  | done (p) : Writes p [] p
  | step {p p' u w rest} (tail : Writes (Function.update p w u) rest p') :
      Writes p ((u, w) :: rest) p'

theorem writes_applyLinks (p : Q → Q) (links : List (Q × Q)) :
    Writes p links (applyLinks p links) := by
  induction links generalizing p with
  | nil => exact .done p
  | cons pair rest ih => exact .step (ih _)

theorem applyLinks_lookup (p f : Q → Q) (links : List (Q × Q))
    (hf : ∀ pair ∈ links, pair.1 = f pair.2) (q : Q) :
    applyLinks p links q = if q ∈ links.map Prod.snd then f q else p q := by
  induction links generalizing p with
  | nil => simp [applyLinks]
  | cons pair rest ih =>
      rcases pair with ⟨u, w⟩
      have hu : u = f w := hf (u, w) List.mem_cons_self
      rw [applyLinks, ih _ (fun pair hp => hf pair (List.mem_cons_of_mem _ hp))]
      by_cases hqr : q ∈ rest.map Prod.snd <;> by_cases hqw : q = w <;>
        simp [hqr, hqw, Function.update, hu]

variable [Fintype Q]

/-- The explicitly recorded discovery writes realize exactly the simultaneous
parent update used in the closure/Representative refinement, even when the
old Parent forest has uncompressed paths. -/
theorem search_parent_writes {root p : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed)
    (hR : Representative.RootMap p root) :
    applyLinks p t.links = Representative.linkBatch p (searchComponents hid hp h).next (active pairs) := by
  let c := searchComponents hid hp h
  have hs := h.shape initial_shape
  have hseen := search_seen h
  have hval : ∀ pair ∈ t.links, pair.1 = c.next pair.2 :=
    fun pair hp' => ((search_link_iff hid hp h pair.1 pair.2).mp hp').2.symm
  change applyLinks p t.links = Representative.linkBatch p c.next (active pairs)
  funext q
  rw [applyLinks_lookup p c.next t.links hval q]
  by_cases ha : q ∈ active pairs
  · simp only [Representative.linkBatch, ite_eq_left ha]
    by_cases ht : q ∈ t.links.map Prod.snd
    · simp [ht]
    · have hroot := active_root hp ha
      have hparent : p q = q := by simpa only [hroot] using (hR q).1
      have hnot : q ∉ retired c := fun hh => ht ((search_targets hid hp h q).mpr hh)
      have hnext : c.next q = q := by
        by_contra hn
        exact hnot (by simp [retired, roots, hroot, hn])
      simp [ht, hparent, hnext]
  · have ht : q ∉ t.links.map Prod.snd := by
      intro ht
      obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp ht
      exact ha (heq ▸ (hseen ▸ (hs.links pair hpair).2.1))
    simp [Representative.linkBatch, ha, ht]

theorem search_parent_correct {root p : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed)
    (hF : Representative.Forest p) (hR : Representative.RootMap p root) :
    Writes p t.links (applyLinks p t.links) ∧
      Representative.Forest (applyLinks p t.links) ∧
      Representative.RootMap (applyLinks p t.links) (searchComponents hid hp h).next := by
  refine ⟨writes_applyLinks _ _, ?_⟩
  rw [search_parent_writes hid hp h hR]
  exact ⟨(searchComponents hid hp h).parent_forest hF hR hp,
    (searchComponents hid hp h).parent_rootMap hR hp⟩

end CompleteReachability.ClosureImplementation.PendingSearch
