import HosoyaArcTentCoefficients

/-! Sums of the absolute coefficients supply uniform errors for the two test polynomials. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
noncomputable section

theorem tent_abs_mass (M : ℕ) :
    ∑ i∈range (32*M),|tentCoeff M i| ≤ 512*(M:ℝ)^2 := by
  calc _ ≤ ∑ _i∈range (32*M),16*(M:ℝ) := by
         apply sum_le_sum
         intro i _
         rw [abs_of_nonneg (tent_nonneg _ _)]
         exact tent_cap _ _
       _ = _ := by simp [nsmul_eq_mul];ring

theorem diff_abs_mass {M : ℕ} (mp : 0<M) :
    ∑ i∈range (32*M+1),|tentDiff M i| ≤ 33*(M:ℝ) := by
  calc _ ≤ ∑ _i∈range (32*M+1),(1:ℝ) := sum_le_sum (fun i _ => difference_cap M i)
       _ ≤ 33*(M:ℝ) := by simp;exact_mod_cast (show 32*M+1≤33*M by omega)

theorem diff_square_mass {M : ℕ} (mp : 0<M) :
    ∑ i∈range (32*M+1),(tentDiff M i)^2 ≤ 33*(M:ℝ) := by
  calc _ ≤ ∑ _i∈range (32*M+1),(1:ℝ) := by
         apply sum_le_sum
         intro i _
         have h := pow_le_pow_left₀ (abs_nonneg _) (difference_cap M i) 2
         simpa [sq_abs] using h
       _ ≤ 33*(M:ℝ) := by simp;exact_mod_cast (show 32*M+1≤33*M by omega)

theorem arc_eval_norm (I : Finset ℕ) (c : ℕ→ℝ) {z : ℂ} (unit : ‖z‖=1) :
    ‖arcEval I c z‖≤∑ i∈I,|c i| := by
  unfold arcEval
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  simp [norm_pow,unit,Real.norm_eq_abs]

#print axioms tent_abs_mass
#print axioms diff_square_mass
end
end Arxiv.«2211.10788».PrimeRotation
