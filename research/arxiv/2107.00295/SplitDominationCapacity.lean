import SplitDominationNumber

/-! Capacity of a split partition, including the imbalance and incidence defects. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V}

def outer (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (c : V) :=
  G.neighborFinset c \ C

theorem core_neighbors (h : Partition G C) {c : V} (hc : c ∈ C) :
    G.neighborFinset c ∩ C=C.erase c := by
  ext x
  simp only [mem_inter,G.mem_neighborFinset,mem_erase]
  exact ⟨fun ⟨ha,hx⟩ => ⟨(Ne.symm ha.ne),hx⟩,fun ⟨hne,hx⟩ => ⟨h.clique hc hx (Ne.symm hne),hx⟩⟩

theorem degree_identity (h : Partition G C) {c : V} (hc : c ∈ C) :
    (outer G C c).card+C.card=G.degree c+1 := by
  have hh := card_sdiff_add_card_inter (G.neighborFinset c) C
  rw [core_neighbors h hc,card_erase_of_mem hc,G.card_neighborFinset_eq_degree] at hh
  have := card_pos.mpr ⟨c,hc⟩
  unfold outer
  omega

theorem outer_cover (h : Partition G C) (hIso : 0 < G.minDegree) :
    C.biUnion (outer G C)=Cᶜ := by
  ext u
  constructor
  · intro hu
    obtain ⟨c,_,hh⟩ := mem_biUnion.mp hu
    exact mem_compl.mpr (mem_sdiff.mp hh).2
  · intro hu
    obtain ⟨c,ha⟩ := (G.degree_pos_iff_exists_adj u).mp (hIso.trans_le (G.minDegree_le_degree u))
    have hc := neighbors_inside h (mem_compl.mp hu) ((G.mem_neighborFinset u c).mpr ha)
    exact mem_biUnion.mpr ⟨c,hc,mem_sdiff.mpr ⟨(G.mem_neighborFinset c u).mpr ha.symm,mem_compl.mp hu⟩⟩

def capacity (d : ℕ) := (d+2)^2/4

theorem partition_order [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree) :
    Fintype.card V ≤ C.card*(G.maxDegree+2-C.card) := by
  obtain ⟨c,hc,_⟩ := max_in_clique h hIso
  let r := G.maxDegree+1-C.card
  have hk : C.card ≤ G.maxDegree+1 := by
    have hd := degree_identity h hc
    have hu := G.degree_le_maxDegree c
    omega
  have hs : r+C.card=G.maxDegree+1 := Nat.sub_add_cancel hk
  have hf (x : V) (hx : x∈C) : (outer G C x).card ≤ r := by
    have hd := degree_identity h hx
    have hu := G.degree_le_maxDegree x
    omega
  have hh := card_biUnion_le_card_mul C (outer G C) r hf
  rw [outer_cover h hIso,card_compl] at hh
  have htot := C.card_le_univ
  rw [show G.maxDegree+2-C.card=r+1 by omega,mul_add,mul_one]
  omega

theorem order_interval [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree) :
    G.maxDegree+1 ≤ Fintype.card V ∧ Fintype.card V ≤ capacity G.maxDegree := by
  refine ⟨G.maxDegree_lt_card_verts,?_⟩
  have hp := partition_order h hIso
  obtain ⟨c,hc,_⟩ := max_in_clique h hIso
  have ht := degree_identity h hc
  have hm := G.degree_le_maxDegree c
  have hsum : C.card+(G.maxDegree+2-C.card)=G.maxDegree+2 := by omega
  have h4 := four_mul_le_sq_add C.card (G.maxDegree+2-C.card)
  rw [hsum,mul_assoc] at h4
  unfold capacity
  omega

#print axioms Arxiv.«2107.00295».SplitSpectrum.degree_identity
#print axioms Arxiv.«2107.00295».SplitSpectrum.order_interval

end Arxiv.«2107.00295».SplitSpectrum
