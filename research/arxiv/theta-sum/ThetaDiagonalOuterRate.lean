import ThetaDivisibleDiagonal

/-! The outer cotangent linearization costs only one odd harmonic sum per denominator. -/
namespace Arxiv.«2501.03234».ThetaDiagonalOuterRate
open Finset Real ThetaDivisibleDiagonal ThetaReciprocalCutoff ThetaCotangentTriangle
noncomputable section

theorem linear_multiple (p u v : ℕ) :
    linearWeight p (u*v)=linearWeight p u/(v:ℝ) := by
  unfold linearWeight
  push_cast
  ring

theorem row {p u : ℕ} (hu : 0<u) (hul : u<p) :
    |(weight p u-linearWeight p u)*∑ k∈range (multiplierCount p u),weight p (u*(2*k+1))|
      ≤oddHarmonic (multiplierCount p u) := by
  have h₀ := (weight_pos hu hul).le
  have hl : weight p u≤linearWeight p u := weight_upper hu hul
  have hh := (abs_le.mp (product_error hu le_rfl hul)).1
  rw [div_self (by exact_mod_cast hu.ne')] at hh
  have hcost : (linearWeight p u-weight p u)*linearWeight p u≤1 := by
    nlinarith only [hh,mul_nonneg h₀ (sub_nonneg.mpr hl)]
  have hw (k : ℕ) (hk : k∈range (multiplierCount p u)) :
      0≤weight p (u*(2*k+1)) := (weight_pos (by positivity) ((multiplier_mem hu (hu.trans hul)).mp hk)).le
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hl),neg_sub,abs_of_nonneg (sum_nonneg hw),mul_sum]
  unfold oddHarmonic
  apply sum_le_sum
  intro k hk
  let v : ℕ := 2*k+1
  have hv : 0<v := by dsimp [v];omega
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have h : weight p (u*v)≤linearWeight p (u*v) := weight_upper (show 0<u*v by positivity) ((multiplier_mem hu (hu.trans hul)).mp hk)
  rw [linear_multiple] at h
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl)).trans
  rw [←mul_div_assoc]
  apply (div_le_div_of_nonneg_right hcost hv'.le).trans_eq
  dsimp [v];push_cast;ring

#print axioms row
end
end Arxiv.«2501.03234».ThetaDiagonalOuterRate
