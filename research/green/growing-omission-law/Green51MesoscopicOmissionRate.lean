import Green51VacancyCalibration

/-! # Finite discrepancy at a growing expected vacancy count -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green53BasisHoles Real
open scoped Classical

noncomputable def budget (n : ℕ) (p : ℝ) : ℝ :=
  (hole_mean n p)^4*((n:ℝ)+2)^3/(2:ℝ)^n

theorem squared_scale {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p) :
    ((hole_mean n p)^2*((2:ℝ)^n*p^3))^2≤budget n p := by
  have h := mul_le_mul_of_nonneg_left (cubic_scale_bound lo hi live)
    (show 0≤(hole_mean n p)^4 by positivity)
  calc _ = (hole_mean n p)^4*(((2:ℝ)^n*p^3)^2) := by ring
       _ ≤ (hole_mean n p)^4*(((n:ℝ)+2)^3/(2:ℝ)^n) := h
       _ = _ := (mul_div_assoc ..).symm

theorem exp_increment {x : ℝ} (lo : 0≤x) (hi : x≤1/2) : Real.exp x-1≤2*x := by
  have h := Real.exp_bound_div_one_sub_of_interval lo (show x<1 by linarith)
  have hh := (le_div_iff₀ (show 0<1-x by linarith)).mp h
  have hcomp : Real.exp x≤1+2*x := by
    apply (le_of_mul_le_mul_right _ (show 0<1-x by linarith))
    nlinarith [mul_nonneg lo (show 0≤1-2*x by linarith)]
  linarith

theorem mesoscopic_rate {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p)
    (small : budget n p≤1/1024) (F : Finset (Cube (n+2)) → ℝ) (hf : ∀ B, 0≤F B ∧ F B≤1) :
    |expect p univ (fun A => F (sites n∩omitted A))-expect (vacancy n p) (sites n) F|≤
      32*Real.sqrt (budget n p) := by
  let z := (2:ℝ)^n*p^3
  let M := hole_mean n p
  have zp : 0≤z := by dsimp [z]; positivity
  have mp : 1≤M := live
  have h := squared_scale lo hi live
  change (M^2*z)^2≤budget n p at h
  have up : M^2*z≤Real.sqrt (budget n p) := Real.le_sqrt_of_sq_le h
  have rem : z≤M^2*z := by nlinarith only [mul_nonneg (show 0≤M^2-1 by nlinarith) zp]
  have low := sq_nonneg (M^2*z)
  have sq := Real.sq_sqrt (low.trans h)
  have sr := Real.sqrt_nonneg (budget n p)
  have zs : z≤1/32 := by nlinarith
  have hpow : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
  have p3 : p^3≤z := by dsimp [z]; nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) (pow_nonneg lo 3)]
  have ph : p≤1/2 := by
    by_contra! bad
    have strict := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤1/2) (by decide : 3≠0)
    nlinarith
  have smallExp := exp_increment (x:=16*z) (by positivity) (by linarith)
  have err := omission_exp_bound lo ph F hf
  have arg : (2:ℝ)^n*(16*p^3)=16*z := by dsimp [z]; ring
  rw [arg] at err
  calc _ ≤ M^2*(Real.exp (16*z)-1) := err
       _ ≤ M^2*(2*(16*z)) := mul_le_mul_of_nonneg_left smallExp (sq_nonneg _)
       _ ≤ _ := by linarith

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.squared_scale
#print axioms Green51GrowingOmissionLaw.exp_increment
#print axioms Green51GrowingOmissionLaw.mesoscopic_rate
