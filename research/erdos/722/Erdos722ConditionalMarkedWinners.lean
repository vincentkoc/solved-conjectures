import Erdos722MarkedPairIncidences
import Erdos722MarkedPairSizeBias

/-! Conditioning on a marked image preserves the pointwise estimates for the remaining winners. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem pinned_winner_sum (U : Finset G) (g : Perm G) (P T : Finset (Finset G × Finset G))
    (target : ∀ t∈T,∃ a : G,t.1.map (Equiv.mulRight a).toEmbedding=t.2) :
    ∑ h∈pinnedFibre U g,(markedWinners P T h).card≤∑ z∈P,(pinnedPairHits U g z).card := by
  classical
  simp only [markedWinners,card_filter,pinnedPairHits]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro h _
  split_ifs with win hit hit
  · exact le_rfl
  · exact False.elim (hit (target _ win))
  · exact Nat.zero_le _
  · exact le_rfl

theorem conditioned_winner_sum {r k δ : ℕ} (hr : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G)
    (P T : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) (target : ∀ t∈T,∃ a : G,t.1.map (Equiv.mulRight a).toEmbedding=t.2)
    (gain : ∀ z∈P,δ≤exposureSaving k (z.1∩U).card (z.2∩U).card)
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre U g,h∈V) :
    (Fintype.card G)^δ*(∑ g∈V,(markedWinners P T g).card)≤
      (((k+1)^2*(2^U.card)^2)*(k.factorial*2^(2*k)))*V.card := by
  apply sum_over_pinned_fibres U V _ _ _ stable
  intro g _
  exact (Nat.mul_le_mul_left _ (pinned_winner_sum U g P T target)).trans
    ((conditional_pair_incidence hr size D uniform thin U room g P source apart gain).trans_eq
      (Nat.mul_assoc ..).symm)

omit [Group G] in
theorem marked_fibre_stable (A B C F : Finset G) (g : Perm G) (hg : g∈pairFibre A C B F)
    (h : Perm G) (hh : h∈pinnedFibre (A∪B) g) : h∈pairFibre A C B F := by
  have same (S : Finset G) (sub : S⊆A∪B) : S.map h.toEmbedding=S.map g.toEmbedding := by
    rw [map_eq_image,map_eq_image]
    exact image_congr (fun x hx => (mem_filter.mp hh).2 x (sub hx))
  have eqA := (mem_filter.mp (mem_filter.mp hg).1).2
  have eqB := (mem_filter.mp hg).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(same A subset_union_left).trans eqA⟩,
    (same B subset_union_right).trans eqB⟩

omit [Group G] [Fintype G] in
/-- A different ordered representative of an unordered block pair cannot lie entirely inside
the exposed two blocks. As soon as it touches them it receives the full conditional saving. -/
theorem touched_other_saving {r k : ℕ} (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) {A B C F : Finset G}
    (a : A∈D) (b : B∈D) (c : C∈D) (f : F∈D) (apart : Disjoint C F)
    (other : (C,F)≠(A,B)) (orient : (C,F)≠(B,A)) (touch : ¬Disjoint (C∪F) (A∪B)) :
    exposureSaving k (C∩(A∪B)).card (F∩(A∪B)).card=1 := by
  have ca : (C∩(A∪B)).card≤k := (card_le_card inter_subset_left).trans_eq (uniform C c)
  have fa : (F∩(A∪B)).card≤k := (card_le_card inter_subset_left).trans_eq (uniform F f)
  rw [exposureSaving,if_pos]
  constructor
  · obtain ⟨x,h⟩ := not_disjoint_iff_nonempty_inter.mp touch
    obtain ⟨hx,hu⟩ := mem_inter.mp h
    rcases mem_union.mp hx with hc|hf
    · have := card_pos.mpr (⟨x,mem_inter.mpr ⟨hc,hu⟩⟩ : (C∩(A∪B)).Nonempty)
      omega
    · have := card_pos.mpr (⟨x,mem_inter.mpr ⟨hf,hu⟩⟩ : (F∩(A∪B)).Nonempty)
      omega
  · by_contra! both
    have all (H : Finset G) (d : H∈D) (n : k≤(H∩(A∪B)).card) : H⊆A∪B := by
      have eq : H∩(A∪B)=H := eq_of_subset_of_card_le inter_subset_left ((uniform H d).le.trans n)
      exact inter_eq_left.mp eq
    have rc := contained_block_rigid D uniform thin (by omega) a b c (all C c both.1)
    have rf := contained_block_rigid D uniform thin (by omega) a b f (all F f both.2)
    have ne : C≠F := by
      intro eq
      have empty : C=∅ := eq.trans (disjoint_self.mp (eq ▸ apart : Disjoint F F))
      have sz := uniform C c
      rw [empty,card_empty] at sz
      omega
    rcases rc with rc|rc <;> rcases rf with rf|rf
    · exact ne (rc.trans rf.symm)
    · exact other (Prod.ext rc rf)
    · exact orient (Prod.ext rc rf)
    · exact ne (rc.trans rf.symm)

#print axioms pinned_winner_sum
#print axioms conditioned_winner_sum
#print axioms marked_fibre_stable
#print axioms touched_other_saving
end
end Erdos722.OddRegularPoisson
