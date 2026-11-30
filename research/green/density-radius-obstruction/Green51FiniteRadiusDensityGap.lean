import Green51CodimensionDensityTransfer

/-! # A finite density bound uniform in the number of frames -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold Green53SectionMaskCodimension
  Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound
open scoped Classical

theorem finite_density_gap {K n s R : ℕ} (hk : 0<K) (hs : 289≤ s) (rad : n+s=2*(R+1))
    (schedule : relation_scale K 16*s≤n) {α : ℝ} (hm : α≤(hamming_tail n R)^K) :
    K*s≤2*(n-Green51.guaranteedMaxCosetDim n α) := by
  have high : (16+1)^2≤ s := hs
  obtain ⟨_,space,_⟩ := admit_relations hk (by decide : 16≤16) high schedule
  have npos : 0<n := by omega
  have rare := word_exception hk (by decide : 16≤16) high schedule
  have tiny : (1/2:ℝ)^n<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨b,good⟩ := good_frame (rare.trans_lt tiny)
  obtain ⟨c,small⟩ := density_transfer b α hm
  have upper := word_dimension good (by omega : n+(s-1)<2*(R+1)) (by omega) c ∅
  have positive := (word_budget_positive hk (by decide : 16≤16) high).2
  have target : quotient_target K 16 s≤n-Green51.guaranteedMaxCosetDim n α := by omega
  have half : s≤2*(s-7*block_unit 16 s) := by unfold block_unit; omega
  calc
    K*s ≤ K*(2*(s-7*block_unit 16 s)) := Nat.mul_le_mul_left K half
    _ = 2*quotient_target K 16 s := by unfold quotient_target; ring
    _ ≤ _ := Nat.mul_le_mul_left 2 target

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.finite_density_gap
