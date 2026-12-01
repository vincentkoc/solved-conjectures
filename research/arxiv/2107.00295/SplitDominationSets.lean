import FormalConjectures.Arxiv.«2107.00295».IndependentDomination

/-! Independent dominating sets from the clique and stable parts of a split graph. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V}

/-- A specified partition into a clique and an independent complement. -/
structure Partition (G : SimpleGraph V) (C : Finset V) : Prop where
  clique : G.IsClique (C : Set V)
  outside : G.IsIndepSet (↑(Cᶜ) : Set V)

def nonneighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v)ᶜ

theorem mem_nonneighbors {x v : V} : x ∈ nonneighbors G v ↔ ¬ G.Adj v x := by
  simp [nonneighbors]

theorem source_or_outside (h : Partition G C) {c x : V} (hc : c ∈ C)
    (hx : x ∈ nonneighbors G c) : x=c ∨ x ∈ Cᶜ := by
  by_cases he : x=c
  · exact Or.inl he
  · exact Or.inr (mem_compl.mpr fun hxc =>
      mem_nonneighbors.mp hx (h.clique hc hxc (Ne.symm he)))

theorem nonneighbors_indep (h : Partition G C) {c : V} (hc : c ∈ C) :
    G.IsIndepSet (↑(nonneighbors G c) : Set V) := by
  intro x hx y hy hxy hAdj
  rcases source_or_outside h hc hx with rfl|ho
  · exact mem_nonneighbors.mp hy hAdj
  rcases source_or_outside h hc hy with rfl|hp
  · exact mem_nonneighbors.mp hx hAdj.symm
  exact h.outside ho hp hxy hAdj

theorem nonneighbors_dominates (c : V) : G.IsDominating (nonneighbors G c : Set V) := by
  intro x
  by_cases hx : G.Adj c x
  · exact Or.inr ⟨c,mem_nonneighbors.mpr (by simp),hx.symm⟩
  · exact Or.inl (mem_nonneighbors.mpr hx)

theorem equals_nonneighbors (h : Partition G C) {D : Finset V} (hD : G.IsIndepDominating D)
    {c : V} (hc : c ∈ C) (hd : c ∈ D) : D=nonneighbors G c := by
  have sub : D ⊆ nonneighbors G c := by
    intro x hx
    apply mem_nonneighbors.mpr
    exact fun ha => hD.1 hd hx ha.ne ha
  apply Subset.antisymm sub
  intro x hx
  rcases hD.2 x with hd'|⟨y,hy,ha⟩
  · exact hd'
  · exact False.elim (nonneighbors_indep h hc hx (sub hy) ha.ne ha)

omit [DecidableRel G.Adj] in
theorem equals_outside {D : Finset V} (h : Partition G C) (hD : G.IsDominating D)
    (hs : Disjoint D C) : D=Cᶜ := by
  have sub : D⊆Cᶜ := by
    intro x hx
    exact mem_compl.mpr (fun hc => disjoint_left.mp hs hx hc)
  apply Subset.antisymm sub
  intro x hx
  rcases hD x with hd|⟨y,hy,ha⟩
  · exact hd
  · exact False.elim (h.outside hx (sub hy) ha.ne ha)

theorem dominates_iff (h : Partition G C) (D : Finset V) : G.IsIndepDominating D ↔
    (D=Cᶜ ∧ G.IsDominating (Cᶜ : Finset V)) ∨ ∃ c ∈ C,D=nonneighbors G c := by
  constructor
  · intro hd
    by_cases hs : Disjoint D C
    · obtain he := equals_outside h hd.2 hs
      exact Or.inl ⟨he,he ▸ hd.2⟩
    · obtain ⟨c,hc,hdc⟩ := not_disjoint_iff.mp hs
      exact Or.inr ⟨c,hdc,equals_nonneighbors h hd hdc hc⟩
  · rintro (⟨rfl,hd⟩|⟨c,hc,rfl⟩)
    · exact ⟨h.outside,hd⟩
    · exact ⟨nonneighbors_indep h hc,nonneighbors_dominates c⟩

#print axioms Arxiv.«2107.00295».SplitSpectrum.dominates_iff

end Arxiv.«2107.00295».SplitSpectrum
