import BondyUniversalPathBlocks

/-! Inject a disjoint path cover into a set of universal vertices. -/

open SimpleGraph Finset

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem universal_path_partition {ι : Type*} [Fintype ι] (S : Finset V)
    (hub : ∀ s ∈ S, ∀ x, s ≠ x → G.Adj s x) (p : ι → List V)
    (path : ∀ i, (p i).IsChain G.Adj) (nd : ∀ i, (p i).Nodup)
    (off : ∀ i x, x ∈ p i → x ∉ S)
    (disj : Pairwise fun i j => (p i).Disjoint (p j))
    (cover : ∀ x ∉ S, ∃ i, x ∈ p i) (slots : Fintype.card ι ≤ S.card)
    (hn : 3 ≤ Fintype.card V) : ∃ a, ∃ w : G.Walk a a, w.IsHamiltonianCycle := by
  classical
  obtain ⟨e : ι ↪ S⟩ := (Function.Embedding.nonempty_of_card_le (α := ι) (β := ↥S) (by simpa using slots))
  let seg : S → List V := Function.extend e p (fun _ => [])
  have hit (i : ι) : seg (e i) = p i := e.injective.extend_apply _ _ _
  have empty (h : S) (no : ¬∃ i, e i = h) : seg h = [] := Function.extend_apply' _ _ _ no
  have witness (h : S) {x : V} (hx : x ∈ seg h) : ∃ i, e i = h ∧ x ∈ p i := by
    by_cases has : ∃ i, e i = h
    · obtain ⟨i,rfl⟩ := has
      exact ⟨i,rfl,hit i ▸ hx⟩
    · simp [empty h has] at hx
  have away (h : S) {x : V} (hx : x ∈ seg h) : x ∉ S := by
    obtain ⟨i,_,hi⟩ := witness _ hx
    exact off i x hi
  let item (h : S) : V × List V := (h.val,seg h)
  let hs := (univ : Finset S).toList
  let bs := hs.map item
  apply cycle_from_universal_blocks G bs
  · intro b hb
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hb
    exact hub h.val h.property
  · intro b hb
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hb
    change (seg h).IsChain _
    by_cases has : ∃ i, e i = h
    · obtain ⟨i,rfl⟩ := has; rw [hit]; exact path i
    · simp [empty h has]
  · change ((hs.map item).flatMap vertexBlock).Nodup
    rw [List.flatMap_map, List.nodup_flatMap]
    constructor
    · intro h _
      change (h.val :: seg h).Nodup
      apply List.nodup_cons.mpr
      refine ⟨fun hx => away _ hx h.property,?_⟩
      by_cases has : ∃ i, e i = h
      · obtain ⟨i,rfl⟩ := has; rw [hit]; exact nd i
      · simp [empty h has]
    · apply (Finset.nodup_toList (univ : Finset S)).imp
      intro h j ne x hx hy
      change x ∈ h.val :: seg h at hx
      change x ∈ j.val :: seg j at hy
      rcases List.mem_cons.mp hx with a | a <;> rcases List.mem_cons.mp hy with b | b
      · exact ne (Subtype.ext (a.symm.trans b))
      · exact away j b (a ▸ h.property)
      · exact away h a (b ▸ j.property)
      · obtain ⟨i,hi,hx⟩ := witness _ a
        obtain ⟨t,ht,hy⟩ := witness _ b
        exact disj (fun eq => ne (hi.symm.trans ((congrArg e eq).trans ht))) hx hy
  · intro x
    apply List.mem_flatMap.mpr
    by_cases hx : x ∈ S
    · let h : S := ⟨x,hx⟩
      exact ⟨item h, List.mem_map.mpr ⟨h,by simp [hs],rfl⟩, by simp [item,vertexBlock,h]⟩
    · obtain ⟨i,hi⟩ := cover x hx
      exact ⟨item (e i),List.mem_map.mpr ⟨e i,by simp [hs],rfl⟩,
        List.mem_cons_of_mem _ (show x ∈ seg (e i) by simpa only [hit] using hi)⟩
  · exact hn

#print axioms Arxiv.«2606.03696».SeparatorCycles.universal_path_partition

end Arxiv.«2606.03696».SeparatorCycles
