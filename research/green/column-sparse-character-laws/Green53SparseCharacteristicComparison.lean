import Green53WalshPhaseExpansion
import Green53CosineGaussianProducts

/-! # Finite Gaussian characteristic bound for coordinate-sparse parity families -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def cubeMean (A : Finset (V J)) (t : V J → ℝ) : ℂ :=
  (∑ x : V J,Complex.exp (Complex.I*∑ r∈A,(t r:ℂ)*character r x))/(2:ℂ)^Fintype.card J

theorem cubeMean_eq (A : Finset (V J)) (t : V J → ℝ) : cubeMean A t=phaseSum A t := by
  unfold cubeMean
  rw [phase_average]
  field_simp

/-- Bounded column incidence controls the characteristic function without any
upper bound on the number of input bits in an individual parity. -/
theorem gaussian_comparison (A : Finset (V J)) (t : V J → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0≤w) (wu : w≤1) (width : ∀ r∈A,|t r|≤w) (small : 2*(D:ℝ)*w≤1)
    (nz : 0∉A) (degree : ∀ j,(active A j).card≤D) :
    ‖cubeMean A t-(Real.exp (∑ r∈A,-(t r)^2/2):ℂ)‖
      ≤ Real.exp ((A.card:ℝ)*2*D*w^3)-1+A.card*w^4 := by
  classical
  let P : ℂ := ∏ r∈A,(Real.cos (t r):ℂ)
  let Q : ℂ := Real.exp (∑ r∈A,-(t r)^2/2)
  have dependent : ‖cubeMean A t-P‖ ≤ Real.exp ((A.card:ℝ)*2*D*w^3)-1 := by
    rw [cubeMean_eq]
    apply (independent_error A t (fun r hr => (Real.abs_sin_le_abs).trans (width r hr))).trans
    apply sub_le_sub_right
    apply (zero_weight A D hw small nz degree).trans
    have bound := Real.prod_one_add_le_exp_sum A (f:=fun _ => 2*(D:ℝ)*w^3) (fun _ => by positivity)
    simpa only [prod_const,sum_const,nsmul_eq_mul,mul_assoc] using bound
  have independent : ‖P-Q‖ ≤ (A.card:ℝ)*w^4 := by
    have err := product_error A t (fun r hr => (width r hr).trans wu)
    have budget : (∑ r∈A,|t r|^4) ≤ (A.card:ℝ)*w^4 := by
      calc
        _ ≤ ∑ _r∈A,w^4 := sum_le_sum fun r hr => pow_le_pow_left₀ (abs_nonneg _) (width r hr) _
        _ = _ := by simp
    simpa only [P,Q,←Complex.ofReal_prod,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using err.trans budget
  have triangle := dist_triangle (cubeMean A t) P Q
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at triangle
  exact triangle.trans (add_le_add dependent independent)
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.cubeMean
#print axioms Green53WalshSyndromeCounts.cubeMean_eq
#print axioms Green53WalshSyndromeCounts.gaussian_comparison
