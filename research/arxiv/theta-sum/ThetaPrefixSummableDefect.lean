import ThetaPrefixEndpointDefect
import ThetaPrefixShrinkingIntervals

/-! A summable two-variable majorant for the transport defects. -/
noncomputable section
open MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaPrefixSummableDefect
open ThetaPrefixShrinkingIntervals ThetaPrefixNeutralBranch ThetaPrefixEndpointDefect

def entry (k s : ℕ) := tailIntegral s (errorTerm k)
def weight (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)^(5/4 : ℝ)

lemma sweight : Summable weight := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)
  apply h.congr
  intro n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  rfl

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

lemma fourth (n : ℕ) : (weight n)^4 = 1/((n : ℝ)+1)^5 := by
  unfold weight
  rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem horizontal (k s : ℕ) :
    entry k s ≤ constant*((k : ℝ)+1)/((s : ℝ)+1)^2 := by
  have hc : 0 ≤ constant*((k : ℝ)+1) := mul_nonneg (zero_le_one.trans constant_ge) (by positivity)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (start_mem s).2
    (ThetaPrefixShrinkingIntervals.integrable (error_cont k) s)
    (intervalIntegrable_const (c := constant*((k : ℝ)+1)*((s : ℝ)+1)⁻¹)) (fun x hx =>
        (width k (x := x) ⟨(start_mem s).1.trans hx.1,hx.2⟩).trans
          (mul_le_mul_of_nonneg_left (by have hh := hx.1; unfold start at hh; linarith) hc))
  apply hi.trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold start
  field_simp
  <;> ring

theorem vertical (k s : ℕ) : entry k s ≤ 1/(((k : ℝ)+1)^2*((s : ℝ)+1)) := by
  apply (error_mass s k).2.trans
  have he : ((k : ℝ)+2)⁻¹ ≤ ((k : ℝ)+1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (show 0 ≤ ((s : ℝ)+1)⁻¹ by positivity)).trans_eq
  simp [inv_pow,one_div]

theorem rectangle (k s : ℕ) : entry k s ≤ constant * (weight k * weight s) := by
  have h0 : 0 ≤ entry k s := (error_mass s k).1
  have cl : 0 ≤ constant := zero_le_one.trans constant_ge
  have h3 : 1 ≤ constant^3 := one_le_pow₀ constant_ge
  have h4 : constant ≤ constant^4 := by nlinarith [mul_nonneg cl (sub_nonneg.mpr h3)]
  have he := mul_le_mul (pow_le_pow_left₀ h0 (vertical k s) 3) (horizontal k s) h0
    (show 0 ≤ (1/(((k : ℝ)+1)^2*((s : ℝ)+1)))^3 by positivity)
  have hr : (1/(((k : ℝ)+1)^2*((s : ℝ)+1)))^3 *
      (constant*((k : ℝ)+1)/((s : ℝ)+1)^2) = constant * ((1/((k : ℝ)+1)^5)*(1/((s : ℝ)+1)^5)) := by
    field_simp
  have hh := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (1/((k : ℝ)+1)^5)*(1/((s : ℝ)+1)^5) by positivity)
  have hp : (entry k s)^4 ≤ (constant*(weight k*weight s))^4 := by
    rw [pow_succ (entry k s) 3,mul_pow,mul_pow,fourth,fourth]
    exact (he.trans_eq hr).trans hh
  exact le_of_not_gt fun h => (not_lt_of_ge hp) (pow_lt_pow_left₀ h (mul_nonneg cl (mul_nonneg (weight_pos k).le (weight_pos s).le)) (by decide))

#print axioms rectangle

end Arxiv.«2501.03234».ThetaPrefixSummableDefect
