import Mathlib

/-! Exponential moments of a cosine over any positive integral number of periods. -/

namespace Green35CircularExponentialMoment

open Real MeasureTheory

private theorem coefficient_bound (s u : ℝ) (hu : u^2 ≤ 1) (n : ℕ) :
    (s*u)^(2*n)/(Nat.factorial (2*n):ℝ) ≤
      (if n=0 then 1-u^2 else 0) + u^2*(s^(2*n)/(Nat.factorial (2*n):ℝ)) := by
  cases n with
  | zero => simp
  | succ m =>
      simp only [Nat.succ_ne_zero, if_false, zero_add]
      have hpow : (u^2)^(m+1) ≤ u^2 := by
        calc
          _ = (u^2)^m * u^2 := pow_succ _ _
          _ ≤ 1 * u^2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg u) hu) (sq_nonneg u)
          _ = _ := one_mul _
      have hs : 0 ≤ s^(2*(m+1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) _
      have hf : (0:ℝ) ≤ Nat.factorial (2*(m+1)) := Nat.cast_nonneg _
      rw [mul_pow, pow_mul u, ← mul_div_assoc, mul_comm (u^2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hs) hf

theorem cosh_contract (s u : ℝ) (hu : u^2 ≤ 1) :
    Real.cosh (s*u) ≤ 1 + u^2 * (Real.cosh s - 1) := by
  have atom : HasSum (fun n : ℕ => if n=0 then (1-u^2) else 0) (1-u^2) :=
    hasSum_ite_eq (0:ℕ) (1-u^2)
  have upper := atom.add ((Real.hasSum_cosh s).mul_left (u^2))
  calc
    _ ≤ (1-u^2)+u^2*Real.cosh s :=
      hasSum_le (coefficient_bound s u hu) (Real.hasSum_cosh (s*u)) upper
    _ = _ := by ring

theorem four_phases (s z : ℝ) :
    Real.exp (s*Real.cos z) + Real.exp (s*Real.cos (z+Real.pi)) +
      Real.exp (s*Real.cos (z+Real.pi/2)) + Real.exp (s*Real.cos (z-Real.pi/2)) ≤
        4*Real.exp (s^2/4) := by
  have hcs := Real.sin_sq_add_cos_sq z
  have hc := cosh_contract s (Real.cos z) (by nlinarith [sq_nonneg (Real.sin z)])
  have hs := cosh_contract s (Real.sin z) (by nlinarith [sq_nonneg (Real.cos z)])
  have hh := Real.cosh_le_exp_half_sq (s/2)
  have he := mul_self_le_mul_self (Real.cosh_pos (s/2)).le hh
  have ht : Real.exp ((s/2)^2/2)*Real.exp ((s/2)^2/2) = Real.exp (s^2/4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [ht] at he
  have hd := Real.cosh_two_mul (s/2)
  rw [show 2*(s/2) = s by ring, Real.sinh_sq] at hd
  rw [Real.cos_add_pi, Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]
  simp only [mul_neg, Real.cosh_eq] at hc hs ⊢
  nlinarith only [hc, hs, he, hd, hcs,
    congrArg (fun x => x*((Real.exp s + Real.exp (-s))/2-1)) hcs, Real.cosh_eq s]

theorem interval_bound {k : ℕ} (hk : 0 < k) (s phase : ℝ) :
    (∫ x in (0:ℝ)..2, Real.exp (s*Real.cos (Real.pi*k*x+phase))) ≤
      2 * Real.exp (s^2/4) := by
  let F := fun x : ℝ => Real.exp (s*Real.cos (Real.pi*k*x+phase))
  have periodic : Function.Periodic F 2 := by
    intro x
    dsimp [F]
    rw [show Real.pi*k*(x+2)+phase = (Real.pi*k*x+phase)+(k:ℝ)*(2*Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have shift (d : ℝ) : (∫ x in (0:ℝ)..2, F (x+d)) = ∫ x in (0:ℝ)..2, F x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using periodic.intervalIntegral_add_eq d 0
  let d : ℝ := 1/(2*(k:ℝ))
  have hd : Real.pi*k*d = Real.pi/2 := by dsimp [d]; field_simp
  have hint (u : ℝ) : IntervalIntegrable (fun x => F (x+u)) volume 0 2 := by
    apply Continuous.intervalIntegrable; dsimp [F]; fun_prop
  have hzero : IntervalIntegrable F volume 0 2 := by simpa using hint 0
  have hpt (x : ℝ) : F x + F (x+2*d) + F (x+d) + F (x+ -d) ≤ 4*Real.exp (s^2/4) := by
    dsimp [F]
    rw [show Real.pi*k*(x+2*d)+phase = Real.pi*k*x+phase+Real.pi by linear_combination 2*hd,
      show Real.pi*k*(x+d)+phase = Real.pi*k*x+phase+Real.pi/2 by linear_combination hd,
      show Real.pi*k*(x+ -d)+phase = Real.pi*k*x+phase-Real.pi/2 by linear_combination -hd]
    exact four_phases s (Real.pi*k*x+phase)
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤2)
    (((hzero.add (hint (2*d))).add (hint d)).add (hint (-d))) intervalIntegrable_const
    (fun x _ => hpt x)
  rw [intervalIntegral.integral_add ((hzero.add (hint (2*d))).add (hint d)) (hint (-d)),
    intervalIntegral.integral_add (hzero.add (hint (2*d))) (hint d),
    intervalIntegral.integral_add hzero (hint (2*d)), shift, shift, shift,
    intervalIntegral.integral_const] at h
  change (∫ x in (0:ℝ)..2, F x) ≤ _
  simp only [sub_zero, smul_eq_mul] at h
  linarith

end Green35CircularExponentialMoment
