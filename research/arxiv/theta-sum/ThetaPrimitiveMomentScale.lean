import ThetaPointwiseOrders
import ThetaPrimitiveMomentBudget

/-! A short polynomial cutoff with enough room for the divisor and harmonic errors. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveMomentScale
open Finset Real Filter
noncomputable section

def scale (q : ℕ) := (q:ℝ)^(1/128:ℝ)
def cutoff (q : ℕ) := ⌊(scale q)^16⌋₊

theorem power (q : ℕ) : (scale q)^128=(q:ℝ) := by
  unfold scale;rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg q)];norm_num

theorem parameters : ∀ᶠ q : ℕ in atTop,
    1024 ≤ scale q ∧ (q.divisors.card:ℝ) ≤ scale q^2 ∧ 1+log (q:ℝ) ≤ scale q ∧
      scale q^16 ≤ 2*cutoff q ∧ (cutoff q:ℝ) ≤ scale q^16 ∧ 0 < cutoff q ∧ cutoff q ≤ q ∧
      scale q^126 ≤ (q.totient:ℝ) := by
  obtain ⟨C,hC,H⟩ := ThetaPointwiseOrders.divisor_bound (by norm_num : (0:ℝ)<1/128)
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ts := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/128)).comp top
  filter_upwards [eventually_ge_atTop (1:ℕ),ts.eventually_ge_atTop (max 1024 C),
    top.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/128)).bound (by norm_num : (0:ℝ)<1/2))] with q hq ht hl
  let x := scale q
  change max 1024 C ≤ x at ht
  have hx := (le_max_left _ _).trans ht
  have hcx := (le_max_right _ _).trans ht
  have x₁ : 1 ≤ x := by linarith only [hx]
  have x₀ : 0 < x := by linarith only [hx]
  have hlog : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast hq)
  change ‖log (q:ℝ)‖ ≤ 1/2*‖x‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hlog,abs_of_pos x₀] at hl
  have hD : (q.divisors.card:ℝ) ≤ x^2 := (H q hq).trans (by rw [pow_two];exact mul_le_mul_of_nonneg_right hcx x₀.le)
  have x16 : 2 ≤ x^16 := by
    have e := pow_le_pow_right₀ x₁ (by decide : 1 ≤ 16)
    simpa only [pow_one] using (show (2:ℝ) ≤ x^1 from by simpa using (show (2:ℝ) ≤ x by linarith)).trans e
  have hN₁ : (cutoff q:ℝ) ≤ x^16 := Nat.floor_le (pow_nonneg x₀.le _)
  have hN₂ : x^16 < (cutoff q:ℝ)+1 := Nat.lt_floor_add_one _
  have posN : 0 < cutoff q := by
    by_contra! h;rw [show cutoff q=0 by omega,Nat.cast_zero] at hN₂;linarith
  have prac : (q:ℝ)=x^128 := (power q).symm
  have hNq : (cutoff q:ℝ) ≤ q := hN₁.trans (prac ▸ pow_le_pow_right₀ x₁ (by decide : 16 ≤ 128))
  have hτ : (q:ℝ) ≤ q.divisors.card*q.totient := by exact_mod_cast ThetaPrimitiveMomentBudget.totient_budget hq
  have hφ : x^126 ≤ (q.totient:ℝ) := by
    apply le_of_mul_le_mul_left (a:=x^2) _ (pow_pos x₀ _)
    rw [←pow_add,show 2+126=128 by decide,←prac]
    exact hτ.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  exact ⟨hx,hD,by linarith only [hx,hl],by linarith only [hN₂,x16],hN₁,posN,by exact_mod_cast hNq,hφ⟩

#print axioms parameters
end
end Arxiv.«2501.03234».ThetaPrimitiveMomentScale
