import Green51CubicPowerSubgroupBias

/-! # complete power traces with the zero field element included -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def penalty (q d : ℕ) : ℝ := ((d:ℝ)*Real.sqrt q+1)/q

theorem complete {j : ℕ} (hj : 0 < j) (c : K) :
    (∑ x : K,additive (x^j*c))=1+transform (fun x : Kˣ => (x:K)^j) c := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : K => additive (x^j*c)) 0]
  simp only [zero_pow hj.ne',zero_mul,additive,map_zero,sign_zero]
  congr 1
  exact (Equiv.sum_comp (unitsEquivNeZero : Kˣ ≃ {x : K // x≠0})
    (fun x : {x : K // x≠0} => sign (Algebra.trace F K (x.val^j*c)))).symm

theorem real_bound {j : ℕ} (hj : 0 < j) (c : K) (nz : c≠0) :
    |((transform (fun x : Kˣ => (x:K)^j) c:ℤ):ℝ)| ≤ (j.gcd (Fintype.card K-1):ℝ)*Real.sqrt (Fintype.card K) := by
  have sq : (transform (fun x : Kˣ => (x:K)^j) c:ℝ)^2 ≤
      (j.gcd (Fintype.card K-1):ℝ)^2*(Fintype.card K:ℝ) := by exact_mod_cast bias_sq hj c nz
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  exact sq

theorem mean_error {j : ℕ} (hj : 0 < j) (c : K) :
    |((∑ x : K,additive (x^j*c):ℤ):ℝ)/(Fintype.card K:ℝ)-
      ((∑ x : K,additive (x*c):ℤ):ℝ)/(Fintype.card K:ℝ)| ≤ penalty (Fintype.card K) (j.gcd (Fintype.card K-1)) := by
  by_cases nz : c=0
  · simp only [nz,mul_zero,sub_self,abs_zero]
    unfold penalty; positivity
  · have sum := orthogonal c
    simp_rw [mul_comm c] at sum
    rw [if_neg nz] at sum
    rw [sum,Int.cast_zero,zero_div,sub_zero,complete hj c,Int.cast_add,Int.cast_one,abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (Fintype.card K:ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_add_le _ _).trans (by simpa [abs_one,add_comm] using add_le_add_right (real_bound hj c nz) 1)

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.complete
#print axioms Green51FrobeniusCubicOrbit.real_bound
#print axioms Green51FrobeniusCubicOrbit.mean_error
