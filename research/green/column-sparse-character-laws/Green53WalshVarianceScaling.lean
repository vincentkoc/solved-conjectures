import Green53WalshTriangularLimits

/-! # Square-root scaling when column incidence grows below the normalization -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology
open scoped Classical
variable {J : ℕ → Type*} [∀ n,Fintype (J n)]

theorem scaled_errors (N D K C h : ℝ) (nn : 0≤N) (dn : 0≤D) (cn : 0≤C) (hp : 0<h)
    (mass : N≤K*h^2) :
    N*2*D*(C/h)^3 ≤ (2*K*C^3)*(D/h) ∧ N*(C/h)^4 ≤ (K*C^4)*(h⁻¹)^2 := by
  constructor
  · calc
      _ ≤ (K*h^2)*2*D*(C/h)^3 := by gcongr
      _ = _ := by field_simp <;> ring
  · calc
      _ ≤ (K*h^2)*(C/h)^4 := by gcongr
      _ = _ := by field_simp <;> ring

theorem normalized_characteristics (A : (n:ℕ) → Finset (V (J n))) (t : (n:ℕ) → V (J n) → ℝ)
    (D : ℕ → ℕ) (h : ℕ → ℝ) {K C : ℝ} (cn : 0≤C)
    (growth : Tendsto h atTop atTop)
    (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, ((A n).card:ℝ)≤K*(h n)^2)
    (width : ∀ᶠ n in atTop, ∀ r∈A n, |t n r|≤C/h n)
    (structure_ok : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n) :
    Tendsto (fun n => ‖cubeMean (A n) (t n) -
      (Real.exp (∑ r∈A n,-(t n r)^2/2):ℂ)‖) atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop,0<h n := growth.eventually_gt_atTop 0
  have inv : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp growth
  have wn : Tendsto (fun n => C/h n) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using inv.const_mul C
  have ln : Tendsto (fun n => 2*(D n:ℝ)*(C/h n)) atTop (𝓝 0) := by
    convert sparse.const_mul (2*C) using 1
    · funext n; ring
    · ring
  refine gaussian_error_tends A t D (fun n => C/h n) width ?_ structure_ok ?_ ?_
  · filter_upwards [hp,wn.eventually_le_const zero_lt_one,ln.eventually_le_const zero_lt_one] with n h1 h2 h3
    exact ⟨div_nonneg cn h1.le,h2,h3⟩
  · refine squeeze_zero' (g:=fun n => (2*K*C^3)*((D n:ℝ)/h n)) ?_ ?_ ?_
    · filter_upwards [hp] with n h1
      positivity
    · filter_upwards [hp,size] with n h1 sz
      exact (scaled_errors _ _ K C _ (by positivity) (by positivity) cn h1 sz).1
    · simpa using sparse.const_mul (2*K*C^3)
  · refine squeeze_zero' (g:=fun n => (K*C^4)*((h n)⁻¹)^2) ?_ ?_ ?_
    · filter_upwards [hp] with n h1
      positivity
    · filter_upwards [hp,size] with n h1 sz
      exact (scaled_errors _ _ K C _ (by positivity) (by positivity) cn h1 sz).2
    · simpa using (inv.pow 2).const_mul (K*C^4)
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.scaled_errors
#print axioms Green53WalshSyndromeCounts.normalized_characteristics
