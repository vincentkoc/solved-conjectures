import Green51PolarPolynomialZeros
import Green51UniformCubeCorrelation

/-! # A finite character-sum bound from a polarized coefficient polynomial -/

open scoped Pointwise

open Finset MvPolynomial Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {s : ℕ}

theorem polar_mass (f : K → ℤ) (P : MvPolynomial (Fin s) K)
    (off : ∀ h,eval h P ≠ 0 → ∑ x : K,cubeProduct f s h x = 0)
    (bound : ∀ h, |∑ x : K,cubeProduct f s h x| ≤ Fintype.card K) :
    mass f (s+1) ≤ ((univ.filter (fun h => eval h P = 0)).card : ℤ)*(Fintype.card K:ℤ)^2 := by
  classical
  rw [cube_mean_squares]
  calc _ ≤ ∑ h : Fin s → K,if eval h P = 0 then (Fintype.card K:ℤ)^2 else 0 := by
             apply sum_le_sum
             intro h _
             by_cases root : eval h P = 0
             · rw [if_pos root,←sq_abs (∑ x : K,cubeProduct f s h x)]
               exact pow_le_pow_left₀ (abs_nonneg _) (bound h) 2
             · simp [root,off h root]
       _ = _ := by rw [←sum_filter]; simp

theorem polar_bound (f : K → ℤ) (P : MvPolynomial (Fin s) K) (ne : P ≠ 0)
    (off : ∀ h,eval h P ≠ 0 → ∑ x : K,cubeProduct f s h x = 0)
    (bound : ∀ h, |∑ x : K,cubeProduct f s h x| ≤ Fintype.card K) :
    |((∑ x : K,f x : ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤ (P.totalDegree:ℝ)/(Fintype.card K:ℝ) := by
  classical
  have pos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have massbound : (mass f (s+1):ℝ) ≤
      ((univ.filter (fun h => eval h P = 0)).card:ℝ)*(Fintype.card K:ℝ)^2 := by
    exact_mod_cast polar_mass f P off bound
  have roots : ((univ.filter (fun h => eval h P = 0)).card:ℝ)*(Fintype.card K:ℝ) ≤
      (P.totalDegree:ℝ)*(Fintype.card K:ℝ)^s := by exact_mod_cast root_count ne
  have h := iterated_cauchy f s
  simp only [meanMass,mass_zero,zero_add,pow_one] at h
  apply h.trans
  apply (div_le_div_iff₀ (pow_pos pos _) pos).mpr
  calc _ ≤ (((univ.filter (fun h => eval h P = 0)).card:ℝ)*(Fintype.card K:ℝ))*(Fintype.card K:ℝ)^2 := by
             calc _ ≤ _ := mul_le_mul_of_nonneg_right massbound pos.le
                  _ = _ := by ring
       _ ≤ ((P.totalDegree:ℝ)*(Fintype.card K:ℝ)^s)*(Fintype.card K:ℝ)^2 :=
             mul_le_mul_of_nonneg_right roots (sq_nonneg _)
       _ = _ := by ring

end Green51ReducedTrace

#print axioms Green51ReducedTrace.polar_mass
#print axioms Green51ReducedTrace.polar_bound
