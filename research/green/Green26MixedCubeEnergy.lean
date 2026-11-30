import Green26TernarySupportMatching
import Green26RowCutWeights

/-! # The second-energy bound from a row cut -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26SubspaceMassGap
  Green26TernarySupportMatching Green26RowCutWeights
open scoped Classical

namespace Green26MixedCubeEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (L : Frame ι) : ℕ := ∑ v, weight v * weight (L v)

theorem expansion (L : Frame ι) : energy L = ∑ T, mass (kernel L T) := by
  classical
  calc
    _ = ∑ v : ι → F, ∑ T : Finset ι, if ∀ i ∈ T, L v i = 0 then weight v else 0 := by
      unfold energy
      apply sum_congr rfl
      intro v _
      rw [Green26TernaryDifferenceWeights.expansion (L v),Finset.mul_sum]
      apply sum_congr rfl
      intro T _
      split <;> simp
    _ = ∑ T : Finset ι, ∑ v : ι → F, if ∀ i ∈ T, L v i = 0 then weight v else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T _
      rw [← Finset.sum_filter]
      unfold mass
      apply Finset.sum_subtype
      intro v
      simp only [mem_filter,mem_univ,true_and]
      change (∀ i ∈ T, L v i = 0) ↔ rows L T v = 0
      exact ⟨fun h => funext (fun i => h i i.property),
        fun h i hi => congrFun h ⟨i,hi⟩⟩

theorem maximum (L : Frame ι) : energy L ≤ 6 ^ Fintype.card ι := by
  rw [expansion,← Green26RowCutWeights.total]
  exact sum_le_sum fun T _ => (bound (kernel L T)).1.trans_eq (cap L T)

theorem cut_budget (L : Frame ι) (σ : Equiv.Perm ι) (hσ : Matches L σ)
    (i j : ι) (he : entry L i (σ j) ≠ 0) (T : Finset ι) :
    4 * mass (kernel L T) + (if i ∈ T ∧ j ∉ T then load T else 0) ≤ 4 * load T := by
  have hcap : capacity (kernel L T) = load T := cap L T
  have h := bound (kernel L T)
  rw [hcap] at h
  split
  · rename_i hcross
    have hl := h.2 (crossing hσ he hcross.1 hcross.2)
    omega
  · omega

theorem second_bound (L : Frame ι) (h : ¬ Monomial L) :
    18 * energy L ≤ 17 * 6 ^ Fintype.card ι := by
  classical
  obtain ⟨σ,hσ⟩ := exists_matching L
  obtain ⟨i,j,hij,he⟩ := extra hσ h
  have hsum := sum_le_sum (s := univ) (fun T _ => cut_budget L σ hσ i j he T)
  simp only [sum_add_distrib,← mul_sum,← expansion,Green26RowCutWeights.total] at hsum
  have hc := Green26RowCutWeights.cut i j hij
  omega

end Green26MixedCubeEnergy

#print axioms Green26MixedCubeEnergy.expansion
#print axioms Green26MixedCubeEnergy.maximum
#print axioms Green26MixedCubeEnergy.cut_budget
#print axioms Green26MixedCubeEnergy.second_bound
