import Erdos478RepeatDeficitInequality

/-! Optimize the second thinning at the prescribed fraction of the
intrinsic scale. The first thinning costs only a polynomial prefactor. -/
open Finset
namespace Erdos478.SampledRepeats
open FiberLogSurvival

noncomputable def rate (c : ℝ) := 1-c+c*Real.log c

theorem positive_rate {c : ℝ} (pc : 0<c) (lc : c<1) : 0<rate c := by
  have inv : 0<c⁻¹ := inv_pos.mpr pc
  have ne : c⁻¹≠1 := fun h ↦ lc.ne (inv_eq_one.mp h)
  have h := Real.log_lt_sub_one_of_pos inv ne
  rw [Real.log_inv] at h
  have m := mul_lt_mul_of_pos_left h pc
  rw [mul_sub,mul_inv_cancel₀ pc.ne',mul_one] at m
  unfold rate
  linarith

theorem entropy_algebra {Q c t e : ℝ} {r : ℕ} (pos : 0≤Q) (pc : 0<c) (lc : c<1)
    (pt : 0<t) (setE : e=1/(1+t)) (h : (r:ℝ)≤c*t)
    (bound : e*Q*c^r≤(1+(1-e)*(1-c)*t)*Real.exp (-((1-e)*(1-c)*t))) :
    Q≤Real.exp 1*(1+t)^2*Real.exp (-(rate c*t)) := by
  have pe : 0<e := setE ▸ (by positivity)
  have se : e≤1 := by rw [setE];apply (div_le_one (by positivity)).mpr;linarith
  have small : e*t≤1 := by rw [setE,div_mul_eq_mul_div];apply (div_le_one (by positivity)).mpr;linarith
  have logc : Real.log c≤0 := Real.log_nonpos pc.le lc.le
  have plog : Real.exp (c*t*Real.log c)≤c^r := by
    calc
      _ ≤ Real.exp ((r:ℝ)*Real.log c) := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h logc)
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log pc]
  let a := (1-e)*(1-c)
  have lead : 1+a*t≤1+t := by
    have ha : a≤1 := (mul_le_one₀ (by linarith : 1-e≤1) (by linarith : 0≤1-c) (by linarith : 1-c≤1))
    linarith [mul_le_mul_of_nonneg_right ha pt.le]
  have ht : e*Q*Real.exp (c*t*Real.log c)≤(1+t)*Real.exp (-(a*t)) :=
    ((mul_le_mul_of_nonneg_left plog (mul_nonneg pe.le pos)).trans bound).trans
      (mul_le_mul_of_nonneg_right lead (Real.exp_pos _).le)
  have move := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(c*t*Real.log c))).le
  simp only [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at move
  have ex : -(a*t)+-(c*t*Real.log c)≤1-rate c*t := by
    have off := mul_le_mul_of_nonneg_left (show 1-c≤1 by linarith) (mul_nonneg pe.le pt.le)
    dsimp [a,rate]
    nlinarith
  have cost : e*Q≤(1+t)*Real.exp (1-rate c*t) := move.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by simpa only [mul_assoc] using ex)) (by positivity))
  rw [setE,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),sub_eq_add_neg,Real.exp_add] at cost
  calc
    Q ≤ _ := cost
    _ = _ := by ring

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.positive_rate
#print axioms Erdos478.SampledRepeats.entropy_algebra
