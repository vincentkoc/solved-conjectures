import Erdos722IntersectionConditionalHits
import Erdos722SignedSteinerObstruction

/-! Bounds for intersection spheres in a Steiner system, uniform over the chosen centre block. -/
namespace Erdos722.PoissonOverlap
open Finset GlobalOverlap
noncomputable section

theorem sphere_flag_bound {v t k i : ℕ} {T : Finset (Finset (Fin v))}
    (e : T.IsBlockDesign t k) (hi : i≤t) (B : Finset (Fin v)) :
    (k-i).choose (t-i)*(neighbors T B i).card ≤ B.card.choose i * (v-i).choose (t-i) := by
  let S := B.powersetCard i
  let F (I : Finset (Fin v)) := T.filter (I⊆·)
  have cover : neighbors T B i ⊆ S.biUnion F := by
    intro H h
    obtain ⟨hT,rank⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨H∩B,mem_powersetCard.mpr ⟨inter_subset_right,rank⟩,
      mem_filter.mpr ⟨hT,inter_subset_left⟩⟩
  have bound := (card_le_card cover).trans (card_biUnion_le ..)
  calc
    _ ≤ (k-i).choose (t-i)*∑ I∈S,(F I).card := Nat.mul_le_mul_left _ bound
    _ = ∑ _I∈S,(v-i).choose (t-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro I hI
      have rank := (mem_powersetCard.mp hI).2
      simpa only [F,rank] using IntegralDesign.flag_count e I (rank.trans_le hi)
    _ = _ := by simp [S]

#print axioms sphere_flag_bound
end
end Erdos722.PoissonOverlap
