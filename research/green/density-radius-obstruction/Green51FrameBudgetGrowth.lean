import Green51FiniteRadiusDensityGap

/-! # An exponential upper bound for the dimension cost per frame -/

open scoped Pointwise

open Green53BasisHoles Green53ExactMedianCaps Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound

theorem scale_exponential (K : ℕ) : relation_scale K 16≤2^(300*(K+1)) := by
  have p : K+1≤2^K := Nat.lt_two_pow_self
  have square := Nat.mul_le_mul p p
  rw [←pow_add] at square
  have le : 2^(K+K)≤2^(289*K) := Nat.pow_le_pow_right (by decide) (by omega)
  have key : (K+1)*(K+1)≤2^(289*K) := square.trans le
  have extra : 2^17*2^(289*K)≤2^(300*(K+1)) := by
    rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ extra
  unfold relation_scale
  apply max_le
  · unfold cap_scale hole_scale
    norm_num
    nlinarith only [key]
  · norm_num
    rw [Nat.mul_comm K 289]
    nlinarith only [key]

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.scale_exponential
