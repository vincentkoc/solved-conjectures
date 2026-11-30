import Green39BlockCoverTransfer
import Green39CouponWindowScale

/-! # Explicit lower estimates for templates with bounded size loss and few exits -/

open Filter Real
open scoped Topology

namespace Green39BernoulliBlockWindow

noncomputable def inclusion (k : ℕ) : ℝ := (1-1/log k)/k
noncomputable def envelope (C : ℝ) (H : ℕ) : ℝ := ((H:ℝ)+2)*exp (C+2*H+1)

theorem density {k : ℕ} (kp : 0<k) (logs : 1≤ log (k:ℝ)) :
    0 ≤ inclusion k ∧ inclusion k ≤ 1 ∧ (k:ℝ)*inclusion k ≤ 1 := by
  have kr : (1:ℝ) ≤ k := by exact_mod_cast kp
  have linv : 1/log (k:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr logs
  have prod : (k:ℝ)*inclusion k=1-1/log k := by unfold inclusion; field_simp
  have pos : 0 ≤ inclusion k := div_nonneg (sub_nonneg.mpr linv) (Nat.cast_nonneg _)
  have up : (k:ℝ)*inclusion k ≤ 1 := by rw [prod]; have := one_div_nonneg.mpr (show 0≤ log (k:ℝ) by linarith); linarith
  exact ⟨pos,le_trans (le_mul_of_one_le_left pos kr) up,up⟩

theorem unavailable {k n H : ℕ} {C : ℝ} (kp : 0<k) (logs : 1≤ log (k:ℝ)) (cn : 0 ≤ C)
    (length : log (k:ℝ)-C-2*H ≤ (n:ℝ)/k) :
    (1-inclusion k)^n ≤ exp (C+2*H+1)/(k:ℝ) := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have lp : 0<log (k:ℝ) := by linarith
  have w : 0≤1-1/log (k:ℝ) := sub_nonneg.mpr ((div_le_one lp).mpr logs)
  have dw : (1-1/log (k:ℝ))*log k=log k-1 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ lp.ne']
  have cost := mul_le_mul_of_nonneg_left length w
  have extra : 0 ≤ (C+2*H)/log (k:ℝ) := by positivity
  have lower : log (k:ℝ)-(C+2*H+1) ≤ (n:ℝ)*inclusion k := by
    unfold inclusion
    simp only [div_eq_mul_inv] at cost dw extra ⊢
    linarith only [cost,dw,extra]
  calc
    _ ≤ (exp (-(inclusion k)))^n := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr (density kp logs).2.1)
      linarith only [add_one_le_exp (-(inclusion k))]
    _ = exp (-((n:ℝ)*inclusion k)) := by rw [←exp_nat_mul];congr 1;ring
    _ ≤ exp (C+2*H+1-log (k:ℝ)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_sub,exp_log kr]

/-- A lower bound for each of at most twice as many output blocks as sample points. -/
theorem accumulation {k r : ℕ} {B x : ℝ} (kp : 0<k) (bn : 0 ≤ B)
    (rare : B/(k:ℝ) ≤ 1/2) (loss : x ≤ B/k) (count : r≤2*k) :
    exp (-(4*B)) ≤ (1-x)^r := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  let v := B/(k:ℝ)
  have vn : 0≤v := div_nonneg bn kr.le
  have base : 0<1-v := by dsimp [v]; linarith
  have log_lb : -(2*v) ≤ log (1-v) := by
    have lo := one_sub_inv_le_log_of_pos base
    have prod : (1-v)*(1-v)⁻¹=(1:ℝ) := mul_inv_cancel₀ base.ne'
    have mult := mul_le_mul_of_nonneg_right (show 1/2≤1-v by dsimp [v]; linarith) (inv_nonneg.mpr base.le)
    have cap : (1-v)⁻¹ ≤ 2 := by linarith only [prod,mult]
    have vb := mul_le_mul_of_nonneg_left cap vn
    linarith only [lo,prod,vb]
  have ub : (r:ℝ) ≤ 2*k := by exact_mod_cast count
  have scaled := mul_le_mul_of_nonneg_right ub (by positivity : 0≤2*v)
  have exact_scale : 2*(k:ℝ)*(2*v)=4*B := by dsimp [v];field_simp;ring
  calc
    _ ≤ exp ((r:ℝ)*log (1-v)) := exp_le_exp.mpr (by linarith only [scaled,exact_scale,mul_le_mul_of_nonneg_left log_lb (Nat.cast_nonneg r)])
    _ = (1-v)^r := by rw [exp_nat_mul,exp_log base]
    _ ≤ _ := pow_le_pow_left₀ base.le (sub_le_sub_left loss _) _

#print axioms density
#print axioms unavailable
#print axioms accumulation

end Green39BernoulliBlockWindow
