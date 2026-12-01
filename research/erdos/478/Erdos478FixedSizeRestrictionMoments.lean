import Erdos478MatchingRetentionPolynomial

/-! Sampling exactly m indices without replacement: count each marked
r-edge submatching by choosing the excluded indices in its complement. -/
namespace Erdos478.IndexRestrictions
open Finset
variable {α β : Type*} [DecidableEq α]

def fixedSupersets (V B : Finset α) (m : ℕ) := (powersetCard m V).filter fun J ↦ B⊆J

theorem fixed_supersets_card {V B : Finset α} (sub : B⊆V) {m : ℕ} (hm : m≤V.card) :
    (fixedSupersets V B m).card=(V.card-B.card).choose (V.card-m) := by
  rw [←card_sdiff_of_subset sub,←card_powersetCard]
  apply card_bij' (fun J _ ↦ V\J) (fun A _ ↦ V\A)
  · intro J hJ
    obtain ⟨hj,bs⟩ := mem_filter.mp hJ
    obtain ⟨jv,jc⟩ := mem_powersetCard.mp hj
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_right V bs,by rw [card_sdiff_of_subset jv,jc]⟩
  · intro A hA
    obtain ⟨ad,ac⟩ := mem_powersetCard.mp hA
    have av := ad.trans sdiff_subset
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩
    · rw [card_sdiff_of_subset av,ac];omega
    · exact subset_sdiff.mpr ⟨sub,disjoint_sdiff.mono_right ad⟩
  · intro J hJ
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hJ).1).1
  · intro A hA
    exact Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hA).1.trans sdiff_subset)

theorem fixed_size_edge_moments (V : Finset α) (E : Finset β) (ends : β → Finset α)
    (inside : ∀ e∈E,ends e⊆V) (two : ∀ e∈E,(ends e).card=2)
    (matchE : (E : Set β).PairwiseDisjoint ends) {m : ℕ} (hm : m≤V.card) (r : ℕ) :
    ∑ J∈powersetCard m V,(surviving E ends J).card.choose r=
      E.card.choose r*(V.card-2*r).choose (V.card-m) := by
  have swap (J : Finset α) (A : Finset β) :
      J∈powersetCard m V ∧ A∈powersetCard r (surviving E ends J) ↔
      J∈fixedSupersets V (A.biUnion ends) m ∧ A∈powersetCard r E := by
    simp only [fixedSupersets,mem_filter,mem_powersetCard,subfamily_survives]
    tauto
  have expand (J : Finset α) : (surviving E ends J).card.choose r=
      ∑ _A∈powersetCard r (surviving E ends J),1 := by simp
  simp_rw [expand]
  rw [sum_comm' swap,←card_powersetCard r E]
  apply sum_const_nat
  intro A hA
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hA
  have inc : A.biUnion ends⊆V := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact inside e (sub he) hx
  rw [←card_eq_sum_ones]
  rw [fixed_supersets_card inc hm,marked_vertices E ends two matchE sub,size]

#print axioms fixedSupersets
#print axioms fixed_supersets_card
#print axioms fixed_size_edge_moments
end Erdos478.IndexRestrictions
