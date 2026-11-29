import Erdos478WeightedCanonicalDeficit
import Erdos478PrimeProportions
import Mathlib.Analysis.Normed.Group.Tannery

/-! Ordinary prime means of the full nearest-return statistic for summably weighted gaps. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology GapDensity RootMoments
noncomputable section

theorem ordinary_eq (X : ℕ) (f : ℕ → ℝ) :
    ordinary X f=((Nat.primeCounting X:ℝ)⁻¹)*(∑ p∈Nat.primesLE X,f p) := rfl

theorem ordinary_coeff_bounds (X k : ℕ) :
    0≤ordinary X (coeff k) ∧ ordinary X (coeff k)≤k := by
  rw [ordinary_eq]
  have pos (p : ℕ) : 0≤coeff k p := Nat.cast_nonneg _
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg (fun p _ => pos p))
  · have bound := sum_le_sum (s:=Nat.primesLE X) (fun p hp => show coeff k p≤(k:ℝ) from
      Nat.cast_le.mpr (coefficient_le (Nat.mem_primesLE.mp hp).2))
    simp only [sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at bound
    by_cases h : Nat.primeCounting X=0
    · simp [h]
    · have z : (Nat.primeCounting X:ℝ)≠0 := by exact_mod_cast h
      calc _ ≤ (Nat.primeCounting X:ℝ)⁻¹*((Nat.primeCounting X:ℝ)*k) :=
             mul_le_mul_of_nonneg_left bound (by positivity)
           _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ z,one_mul]

theorem ordinary_expansion (X : ℕ) (w : ℕ → ℝ) :
    ordinary X (weightedDeficit w)=∑' k,w k*ordinary X (coeff k) := by
  rw [tsum_eq_sum (s:=range (X+1)) (fun k out => ?_)]
  · simp_rw [ordinary_eq]
    rw [sum_congr rfl (fun p hp => extend_weight ((Nat.mem_primesLE.mp hp).1.trans (Nat.le_succ X)) w),sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [←mul_sum];ring
  · rw [ordinary_eq]
    have edge : X+1≤k := Nat.le_of_not_gt (fun h => out (mem_range.mpr h))
    have zero : ∑ p∈Nat.primesLE X,coeff k p=0 := sum_eq_zero fun p hp =>
      outside_coeff ((Nat.mem_primesLE.mp hp).1.trans ((Nat.le_succ X).trans edge))
    rw [zero,mul_zero,mul_zero]

theorem full_weighted_mean (pit : DegreeOnePrimeIdealTheorem) (w : ℕ → ℝ)
    (finite : Summable (fun k => |w k| *(k:ℝ))) :
    Tendsto (fun X => ordinary X (weightedDeficit w)) atTop (𝓝 (∑' k,if 2≤k then w k else 0)) := by
  simp_rw [ordinary_expansion]
  apply tendsto_tsum_of_dominated_convergence finite
  · intro k
    by_cases hk : 2≤k
    · rw [if_pos hk]
      simpa only [countingAverage,mul_one] using (coefficient_mean (countingAverage pit) hk).const_mul (w k)
    · rw [if_neg hk]
      have zero (X : ℕ) : ordinary X (coeff k)=0 := by
        rw [ordinary_eq,sum_eq_zero (fun p hp => low_coeff (Nat.mem_primesLE.mp hp).2 (by omega)),mul_zero]
      simp only [zero,mul_zero]
      exact tendsto_const_nhds
  · exact Eventually.of_forall fun X k => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ordinary_coeff_bounds X k).1]
      exact mul_le_mul_of_nonneg_left (ordinary_coeff_bounds X k).2 (abs_nonneg _)

#print axioms ordinary_eq
#print axioms ordinary_coeff_bounds
#print axioms ordinary_expansion
#print axioms full_weighted_mean
end
end Erdos478.ReturnSpectrum
