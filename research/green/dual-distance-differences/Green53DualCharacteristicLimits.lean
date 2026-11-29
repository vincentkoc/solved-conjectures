import Green53DualCharacteristicComparison
import Green53WalshVarianceScaling

/-! # Gaussian approximation when each fixed order of parity relations disappears -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts CunninghamChain.OrbitMoments
open scoped Classical
variable {J P:ℕ→Type*} [∀ n,Fintype (J n)] [∀ n,Fintype (P n)]

theorem transform_limit (r:(n:ℕ)→P n→V (J n)) (a:(n:ℕ)→P n→ℝ) (V₀:ℝ)
    (ind:∀ d,∀ᶠ n in atTop,ShortIndependent (r n) d)
    (small:∀ᶠ n in atTop,∀ p,|a n p|≤1/2)
    (energy:∀ᶠ n in atTop,∑ p,(a n p)^2≤V₀)
    (fourth:Tendsto (fun n=>∑ p,|a n p|^4) atTop (𝓝 0)) :
    Tendsto (fun n=>‖transform (uniformWeight (J n)) (reading (r n) (a n))-
      (Real.exp (∑ p,-(a n p)^2/2):ℂ)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have powlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)
  have rate : Tendsto (fun k:ℕ=>(1/4:ℝ)^k*(4*Real.exp (4*V₀))) atTop (𝓝 0) := by
    simpa using powlim.mul_const (4*Real.exp (4*V₀))
  obtain ⟨K,hK⟩ := (rate.eventually_lt_const (half_pos ep)).exists
  filter_upwards [ind (2*K),small,energy,fourth.eventually_lt_const (half_pos ep)] with n hn sn en fn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine (finite_gaussian _ _ K hn sn).trans_lt ?_
  rw [pow_mul,show (1/2:ℝ)^2=1/4 by norm_num]
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left en (by norm_num : 0≤(4:ℝ)))
  have major := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num : 0≤(4:ℝ)))
    (by positivity : 0≤(1/4:ℝ)^K)
  linarith

theorem cube_transform {L:Type*} [Fintype L] (A:Finset (V L)) (a:V L→ℝ) :
    transform (uniformWeight L) (reading (fun p:A=>p.val) (fun p=>a p.val))=cubeMean A a := by
  unfold transform cubeMean
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  have score : reading (fun p:A=>p.val) (fun p=>a p.val) x=
      ∑ r∈A,a r*(Green51Hadamard.sign (form r x):ℝ) :=
    sum_coe_sort A (fun r=>a r*(Green51Hadamard.sign (form r x):ℝ))
  rw [score]
  simp [uniformWeight,phase,character,div_eq_mul_inv,mul_comm]

theorem cube_limit (A:(n:ℕ)→Finset (V (J n))) (a:(n:ℕ)→V (J n)→ℝ)
    (V₀:ℝ) (ind:∀ d,∀ᶠ n in atTop,ShortIndependent (fun r:A n=>r.val) d)
    (small:∀ᶠ n in atTop,∀ r∈A n,|a n r|≤1/2)
    (energy:∀ᶠ n in atTop,∑ r∈A n,(a n r)^2≤V₀)
    (fourth:Tendsto (fun n=>∑ r∈A n,|a n r|^4) atTop (𝓝 0)) :
    Tendsto (fun n=>‖cubeMean (A n) (a n)-(Real.exp (∑ r∈A n,-(a n r)^2/2):ℂ)‖) atTop (𝓝 0) := by
  have h := transform_limit (fun n (r:A n)=>r.val) (fun n (r:A n)=>a n r) V₀ ind
    (small.mono fun n hn r=>hn r r.property) ?_ ?_
  · have eq (n:ℕ) := sum_coe_sort (A n) (fun r=> -(a n r)^2/2)
    simpa only [cube_transform,eq] using h
  · filter_upwards [energy] with n en
    exact (sum_coe_sort (A n) (fun r=>(a n r)^2)).le.trans en
  · exact fourth.congr fun n=>(sum_coe_sort (A n) (fun r=>|a n r|^4)).symm

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.transform_limit
#print axioms Green53DualDistancePairs.cube_transform
#print axioms Green53DualDistancePairs.cube_limit
