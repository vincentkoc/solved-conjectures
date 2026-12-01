import SplitDominationSets

/-! The independent domination number of a split graph from its order and maximum degree. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V}

theorem neighbors_inside (h : Partition G C) {u : V} (hu : u ∉ C) : G.neighborFinset u ⊆ C := by
  intro v hv
  by_contra ho
  have ha := (G.mem_neighborFinset u v).mp hv
  exact h.outside (mem_compl.mpr hu) (mem_compl.mpr ho) ha.ne ha

theorem clique_degree (h : Partition G C) {u c : V} (hu : u ∉ C) (hc : c ∈ C)
    (ha : G.Adj c u) : C.card ≤ G.degree c := by
  have hsub : insert u (C.erase c) ⊆ G.neighborFinset c := by
    intro x hx
    apply (G.mem_neighborFinset c x).mpr
    rcases mem_insert.mp hx with rfl|he
    · exact ha
    · obtain ⟨hne,hxc⟩ := mem_erase.mp he
      exact h.clique hc hxc (Ne.symm hne)
  have hcount := card_le_card hsub
  rw [card_insert_of_notMem (fun h' => hu (mem_of_mem_erase h')),card_erase_of_mem hc,
    G.card_neighborFinset_eq_degree] at hcount
  have := card_pos.mpr ⟨c,hc⟩
  omega

theorem max_in_clique [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree) :
    ∃ c ∈ C,G.degree c=G.maxDegree := by
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  by_cases hc : v ∈ C
  · exact ⟨v,hc,hv.symm⟩
  obtain ⟨c,ha⟩ := (G.degree_pos_iff_exists_adj v).mp (hIso.trans_le (G.minDegree_le_degree v))
  have hcc := neighbors_inside h hc ((G.mem_neighborFinset v c).mpr ha)
  have hsmall : G.degree v ≤ C.card := card_le_card (neighbors_inside h hc)
  exact ⟨c,hcc,(G.degree_le_maxDegree c).antisymm (hv ▸ hsmall.trans (clique_degree h hc hcc ha.symm))⟩

theorem card_nonneighbors (v : V) : (nonneighbors G v).card=Fintype.card V-G.degree v := by
  rw [nonneighbors,card_compl,G.card_neighborFinset_eq_degree]

theorem number_formula [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree) :
    G.indepDominationNumber=Fintype.card V-G.maxDegree := by
  obtain ⟨c,hc,hmax⟩ := max_in_clique h hIso
  let s := nonneighbors G c
  have hw : G.IsNIndepDominatingSet (Fintype.card V-G.maxDegree) s :=
    ⟨nonneighbors_indep h hc,nonneighbors_dominates c,by simpa [s,hmax] using card_nonneighbors (G:=G) c⟩
  unfold indepDominationNumber
  refine le_antisymm ?_ ?_
  · apply Nat.sInf_le
    exact ⟨s,hw⟩
  apply le_csInf (show {b | ∃ D : Finset V,G.IsNIndepDominatingSet b D}.Nonempty from ⟨_,s,hw⟩)
  rintro b ⟨D,hd⟩
  rw [← hd.card_eq]
  rcases (dominates_iff h D).mp ⟨hd.isIndep,hd.isDominating⟩ with ⟨rfl,ht⟩|⟨v,hv,rfl⟩
  · obtain hh := ht c
    rcases hh with he|⟨u,hu,ha⟩
    · exact False.elim ((mem_compl.mp he) hc)
    have hd' := (clique_degree h (mem_compl.mp hu) hc ha).trans (G.degree_le_maxDegree c)
    rw [card_compl]
    omega
  · rw [card_nonneighbors]
    exact Nat.sub_le_sub_left (G.degree_le_maxDegree v) _

#print axioms Arxiv.«2107.00295».SplitSpectrum.number_formula

end Arxiv.«2107.00295».SplitSpectrum
