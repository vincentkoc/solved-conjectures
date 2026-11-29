import Mathlib

/-! Squared Fourier coefficients of one odd Euler factor in the prime-conductor model. -/
namespace Arxiv.«2501.03234».ThetaLocalConductorFactor
noncomputable section

theorem shifted {r : ℝ} (hr : ‖r‖<1) (a : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1+a)^2*r^n)
      (2/(1-r)^3+(2*a-1)/(1-r)^2+a^2/(1-r)) := by
  have h₂ := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left (2:ℝ)
  have h₁ := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left (2*a-1)
  have h₀ := (hasSum_geometric_of_norm_lt_one hr).mul_left (a^2)
  have h := (h₂.add h₁).add h₀
  rw [show 2/(1-r)^3+(2*a-1)/(1-r)^2+a^2/(1-r) =
    2*(1/(1-r)^(2+1))+(2*a-1)*(1/(1-r)^(1+1))+a^2*(1-r)⁻¹ by ring]
  refine h.congr_fun fun n => ?_
  simp only [Nat.cast_choose_two,Nat.choose_one_right,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

def factor (t : ℝ) : ℝ :=
  (1+3/t^2+1/t^4)/(1-1/t^2)^3 + t^2/((t-1)^2*(t^2-1)^2)

theorem coefficients {t : ℝ} (ht : 1<t) :
    (t/((t-1)*(t^2-1)))^2 +
      ∑' n : ℕ, (((n:ℝ)+1+1/(t^2-1))/t^n)^2 = factor t := by
  have ht₀ : 0<t := by linarith
  have ht₂ : 1<t^2 := by nlinarith
  have hr : ‖(1/t^2:ℝ)‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 ht₂
  have e := (shifted hr (1/(t^2-1))).tsum_eq
  have h (n : ℕ) : (((n:ℝ)+1+1/(t^2-1))/t^n)^2 =
      ((n:ℝ)+1+1/(t^2-1))^2*(1/t^2)^n := by
    simp only [div_pow,one_pow]
    rw [←pow_mul,←pow_mul,mul_comm n 2,div_eq_mul_one_div]
  simp_rw [h]
  rw [e,factor]
  rw [show 1-1/t^2=(t^2-1)/t^2 by field_simp]
  field_simp [ne_of_gt ht₀,ne_of_gt (sub_pos.mpr ht),ne_of_gt (sub_pos.mpr ht₂)]
  <;> ring

theorem odd_expansion {t : ℝ} (ht : 1<t) {z : ℂ} (hz : ‖z‖=1) :
    -(t:ℂ)/(((t:ℂ)-1)*((t:ℂ)^2-1))*z⁻¹ +
      ∑' n : ℕ, ((n:ℂ)+1+1/((t:ℂ)^2-1))*(z/t)^n =
    (1+(((t:ℂ)+1)-(t:ℂ)*z⁻¹-z)/(((t:ℂ)-1)*((t:ℂ)^2-1)))/(1-z/t)^2 := by
  have ht₀ : 0<t := by linarith
  have htz : (t:ℂ)≠0 := by exact_mod_cast ht₀.ne'
  have hz₀ : z≠0 := by intro e; simp [e] at hz
  have hr : ‖z/(t:ℂ)‖<1 := by
    rw [norm_div,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht₀]
    exact (div_lt_one ht₀).2 ht
  have hn : 1-z/(t:ℂ)≠0 := sub_ne_zero.mpr fun h => by simpa [←h] using hr
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h₀ := (hasSum_geometric_of_norm_lt_one hr).mul_left (1/((t:ℂ)^2-1))
  have e : HasSum (fun n : ℕ => ((n:ℂ)+1+1/((t:ℂ)^2-1))*(z/t)^n)
      (1/(1-z/(t:ℂ))^2 + (1/((t:ℂ)^2-1))*(1-z/t)⁻¹) := by
    refine (h₁.add h₀).congr_fun fun n => ?_
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    ring
  rw [e.tsum_eq]
  have h₁t : (t:ℂ)-1≠0 := by exact_mod_cast (sub_pos.mpr ht).ne'
  have h₂t : (t:ℂ)^2-1≠0 := by exact_mod_cast (show t^2-1≠0 by nlinarith)
  have hx : (t:ℂ)-z≠0 := sub_ne_zero.mpr fun e => hn (by rw [←e,div_self htz,sub_self])
  rw [show 1-z/(t:ℂ)=((t:ℂ)-z)/t by field_simp]
  field_simp [htz,hz₀,h₁t,h₂t,hx]
  <;> ring

#print axioms shifted
#print axioms coefficients
#print axioms odd_expansion
end
end Arxiv.«2501.03234».ThetaLocalConductorFactor
