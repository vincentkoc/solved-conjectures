import SplitDominationCapacity

/-! A certificate for the loss from maximum order in an isolate-free split graph. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V}

def Parents (G : SimpleGraph V) (C : Finset V) (p : V → V) : Prop :=
  ∀ u ∈ Cᶜ,p u ∈ C ∧ G.Adj u (p u)

theorem parents_exist (h : Partition G C) (hIso : 0 < G.minDegree) : ∃ p,Parents G C p := by
  classical
  have parent (u : V) (hu : u ∈ Cᶜ) : ∃ c ∈ C,G.Adj u c := by
    obtain ⟨c,ha⟩ := (G.degree_pos_iff_exists_adj u).mp (hIso.trans_le (G.minDegree_le_degree u))
    exact ⟨c,neighbors_inside h (mem_compl.mp hu) ((G.mem_neighborFinset u c).mpr ha),ha⟩
  refine ⟨fun u => if hu : u∈Cᶜ then (parent u hu).choose else u,?_⟩
  intro u hu
  simpa only [dif_pos hu] using (parent u hu).choose_spec

def children (C : Finset V) (p : V → V) (c : V) : Finset V := Cᶜ.filter (p · = c)

theorem children_subset {p : V → V} (hp : Parents G C p) (c : V) :
    children C p c ⊆ outer G C c := by
  intro u hu
  obtain ⟨hout,he⟩ := mem_filter.mp hu
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset c u).mpr (he ▸ (hp u hout).2.symm),mem_compl.mp hout⟩

omit [DecidableRel G.Adj] in
theorem children_sum {p : V → V} (hp : Parents G C p) :
    ∑ c ∈ C,(children C p c).card=(Cᶜ).card :=
  (card_eq_sum_card_fiberwise (fun u hu => (hp u hu).1)).symm

theorem defect_identity [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree)
    {p : V → V} (hp : Parents G C p) :
    let d := G.maxDegree
    let r := d+1-C.card
    capacity d-Fintype.card V =
      (capacity d-C.card*(r+1)) +
      (∑ c ∈ C,(r-(outer G C c).card)) +
      ∑ c ∈ C,((outer G C c) \ children C p c).card := by
  dsimp only
  let r := G.maxDegree+1-C.card
  obtain ⟨a,ha,_⟩ := max_in_clique h hIso
  have hka := degree_identity h ha
  have hda := G.degree_le_maxDegree a
  have hr : r+C.card=G.maxDegree+1 := by dsimp [r]; omega
  have hub (c : V) (hc : c∈C) : (outer G C c).card ≤ r := by
    have := degree_identity h hc
    have := G.degree_le_maxDegree c
    omega
  have hdel (c : V) : ((outer G C c) \ children C p c).card=
      (outer G C c).card-(children C p c).card := card_sdiff_of_subset (children_subset hp c)
  have hsum : (∑ c ∈ C,(r-(outer G C c).card))=C.card*r-∑ c ∈ C,(outer G C c).card := by
    rw [sum_tsub_distrib _ hub]; simp
  have hex : (∑ c ∈ C,((outer G C c) \ children C p c).card)=
      (∑ c ∈ C,(outer G C c).card)-(Cᶜ).card := by
    simp_rw [hdel]
    rw [sum_tsub_distrib _ (fun c _ => card_le_card (children_subset hp c)),children_sum hp]
  have upper : (∑ c ∈ C,(outer G C c).card) ≤ C.card*r := by
    simpa using sum_le_sum hub
  have lower : (Cᶜ).card ≤ ∑ c ∈ C,(outer G C c).card := by
    rw [← children_sum hp]
    exact sum_le_sum fun c _ => card_le_card (children_subset hp c)
  have hbal : C.card*(r+1) ≤ capacity G.maxDegree := by
    have := four_mul_le_sq_add C.card (r+1)
    rw [show C.card+(r+1)=G.maxDegree+2 by omega,mul_assoc] at this
    unfold capacity
    omega
  change capacity G.maxDegree-Fintype.card V =
    (capacity G.maxDegree-C.card*(r+1)) + (∑ c ∈ C,(r-(outer G C c).card)) +
    ∑ c ∈ C,((outer G C c) \ children C p c).card
  rw [hsum,hex]
  rw [mul_add,mul_one] at *
  have hn := C.card_le_univ
  rw [card_compl] at *
  omega

#print axioms Arxiv.«2107.00295».SplitSpectrum.parents_exist
#print axioms Arxiv.«2107.00295».SplitSpectrum.defect_identity

end Arxiv.«2107.00295».SplitSpectrum
