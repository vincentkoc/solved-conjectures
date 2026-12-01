import Green51InverseCubicScaling

/-! # A uniform moment bound for the reciprocal cubic and linear phases -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem one_orbit (a b : K) :
    ((∑ u : K,additive (a*u^3+b*u):ℤ):ℝ) ≤
      2*Real.sqrt (Fintype.card K:ℝ)+(if a=0 then (Fintype.card K:ℝ) else 0) := by
  classical
  by_cases az : a=0
  · rw [if_pos az]
    have bounded (u : K) : additive (a*u^3+b*u) ≤ 1 := by unfold additive sign; split <;> decide
    have whole := sum_le_sum (s := (univ : Finset K)) (fun u _ => bounded u)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at whole
    have hr : ((∑ u : K,additive (a*u^3+b*u):ℤ):ℝ) ≤ (Fintype.card K:ℝ) := by exact_mod_cast whole
    linarith [Real.sqrt_nonneg (Fintype.card K:ℝ)]
  · rw [if_neg az,add_zero]
    exact (le_abs_self _).trans (cubic_sum_absolute az b)

theorem exceptional_count {a : K} (nonzero : a≠0) (s : ℕ) :
    (∑ h : Fin s → K,∑ x : K,(if coefficient 3 a s h x=0 then (Fintype.card K:ℝ) else 0)) =
      (Green51ReciprocalPowers.zeroes K 3 s:ℝ)*(Fintype.card K:ℝ) := by
  classical
  unfold Green51ReciprocalPowers.zeroes coefficient
  simp only [mul_eq_zero,nonzero,false_or,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro h _
  simp only [←sum_filter,sum_const,nsmul_eq_mul]

theorem phase_moment_upper {a : K} (nonzero : a≠0) (b : K) (s : ℕ) :
    (((Fintype.card K:ℝ)-1)*(phaseMoment a b s:ℝ)) ≤
      (Fintype.card K:ℝ)^(s+1)*(2*Real.sqrt (Fintype.card K:ℝ)+(((2^s-1)*4+2^s:ℕ):ℝ)) := by
  classical
  let q : ℝ := Fintype.card K
  let C : ℕ := (2^s-1)*4+2^s
  have nonneg : 0 ≤ q := by dsimp [q]; positivity
  have count : (Green51ReciprocalPowers.zeroes K 3 s:ℝ) ≤ (C:ℝ)*q^s := by
    dsimp only [q,C]
    exact_mod_cast Green51ReciprocalPowers.power_zero_bound (K := K) 3 (by decide) s
  have exactSum : (q-1)*(phaseMoment a b s:ℝ)+q^(s+1) =
      ∑ h : Fin s → K, ∑ x : K, ((∑ u : K, additive (coefficient 3 a s h x*u^3+coefficient 1 b s h x*u):ℤ):ℝ) := by
    dsimp [q]
    exact_mod_cast sum_dilations a b s
  have upper := sum_le_sum (s := (univ : Finset (Fin s → K))) (fun h _ =>
    sum_le_sum (s := (univ : Finset K)) (fun x _ => one_orbit (coefficient 3 a s h x) (coefficient 1 b s h x)))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    exceptional_count nonzero] at upper
  have large : (q-1)*(phaseMoment a b s:ℝ)+q^(s+1) ≤
      q^s*(q*(2*Real.sqrt q))+(Green51ReciprocalPowers.zeroes K 3 s:ℝ)*q := by
    exact exactSum.trans_le upper
  change (q-1)*(phaseMoment a b s:ℝ) ≤ q^(s+1)*(2*Real.sqrt q+(C:ℝ))
  rw [pow_succ] at large ⊢
  nlinarith only [large,mul_le_mul_of_nonneg_right count nonneg,mul_nonneg (pow_nonneg nonneg s) nonneg]

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.one_orbit
#print axioms Green51CompressedCubicRows.exceptional_count
#print axioms Green51CompressedCubicRows.phase_moment_upper
