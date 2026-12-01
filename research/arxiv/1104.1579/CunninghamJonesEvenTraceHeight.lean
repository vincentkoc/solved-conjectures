import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.CauchyBound

/-! A uniform bound on the complex unit circle bounds every positive integral root. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset
open scoped NNReal
noncomputable section

theorem circle_l2_bound (p : ℂ[X]) {B : ℝ}
    (bound : ∀ z : ℂ, ‖z‖=1 → ‖p.eval z‖ ≤ B) :
    ∑ i ∈ p.support, ‖p.coeff i‖^2 ≤ B^2 := by
  rw [p.sum_sq_norm_coeff_eq_circleAverage]
  apply Real.circleAverage_mono_on_of_le_circle
  · apply ContinuousOn.circleIntegrable'
    fun_prop
  · intro z hz
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply bound
    simpa [Metric.mem_sphere,dist_zero_right] using hz

theorem circle_coeff_bound (p : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ z : ℂ, ‖z‖=1 → ‖p.eval z‖ ≤ B) (i : ℕ) : ‖p.coeff i‖ ≤ B := by
  by_cases hi : i ∈ p.support
  · have h := (Finset.single_le_sum (fun j (_ : j ∈ p.support) => sq_nonneg ‖p.coeff j‖) hi).trans
      (circle_l2_bound p bound)
    nlinarith [norm_nonneg (p.coeff i)]
  · simp_all [Polynomial.mem_support_iff]

theorem cauchy_of_coeff_bound (p : ℂ[X]) {B : ℝ≥0}
    (leading : 1 ≤ ‖p.leadingCoeff‖₊) (bound : ∀ i, ‖p.coeff i‖₊ ≤ B) :
    p.cauchyBound ≤ B+1 := by
  unfold Polynomial.cauchyBound
  refine add_le_add ?_ le_rfl
  exact (div_le_self (by positivity) leading).trans (Finset.sup_le fun i _ => bound i)

theorem integer_root_bound (p : ℤ[X]) (hp : p≠0) {B : ℕ}
    (bound : ∀ z : ℂ, ‖z‖=1 → ‖p.eval₂ (Int.castRingHom ℂ) z‖ ≤ B)
    {m : ℕ} (root : p.eval (m:ℤ)=0) : m < B+1 := by
  let f := p.map (Int.castRingHom ℂ)
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hf : f≠0 := by simpa [f,Polynomial.map_eq_zero_iff inj] using hp
  have hz : f.IsRoot (m:ℂ) := by
    have h : p.IsRoot (m:ℤ) := root
    simpa [f] using (h.map (f:=Int.castRingHom ℂ))
  have lc : (1:ℝ≥0) ≤ ‖f.leadingCoeff‖₊ := by
    change (1:ℝ) ≤ ‖f.leadingCoeff‖
    rw [show f.leadingCoeff=(p.leadingCoeff:ℂ) from leadingCoeff_map_of_injective inj _,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  have hb (i : ℕ) : ‖f.coeff i‖₊ ≤ (B:ℝ≥0) := by
    change ‖f.coeff i‖ ≤ (B:ℝ)
    apply circle_coeff_bound _ (by positivity) _ i
    simpa only [f,eval_map] using bound
  have h := hz.norm_lt_cauchyBound hf |>.trans_le (cauchy_of_coeff_bound f lc hb)
  change ‖(m:ℂ)‖ < ((B:ℝ)+1) at h
  rw [Complex.norm_natCast] at h
  exact_mod_cast h

#print axioms integer_root_bound
end
end CunninghamChain.JonesEvenTrace
