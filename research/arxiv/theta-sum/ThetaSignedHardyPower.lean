import ThetaHardyMomentCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Signed powers of normalized canonical Hardy rows and their primitive rational coefficients. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaSignedHardyPower
open ThetaHardyMomentCutoff ThetaSignedRowRemainder ThetaSignedExtremeSpectrum
open ThetaHardyExtremeCutoff ThetaExtremeHardyLabels ThetaPrimitiveHardyInjection
open ThetaDiagonal (sign)
def tilt (d x : ℝ) := x*|x|^d
def moment (p : ℕ) (d : ℝ) := ∑ h ∈ evenRows p, tilt d (value p h)
def model (p H : ℕ) [Fact p.Prime] (d : ℝ) :=
  ∑ z ∈ labels H, (sign (slope p z.1 z.2) : ℝ)*(weight z)^(1+d)

lemma abs_tilt {d : ℝ} (hd : 0≤d) (x : ℝ) : |tilt d x|=|x|^(1+d) := by
  rw [tilt,abs_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),add_comm,
    rpow_add_one' (abs_nonneg _) (by linarith : d+1≠0),mul_comm]

lemma neg_tilt (d x : ℝ) : tilt d (-x) = -tilt d x := by simp [tilt]
lemma pos_tilt {d x : ℝ} (hd : 0≤d) (hx : 0≤x) : tilt d x=x^(1+d) := by
  rw [tilt,abs_of_nonneg hx,add_comm,rpow_add_one' hx (by linarith : d+1≠0),mul_comm]

lemma power_lip {d x y : ℝ} (hd : 0≤d) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x^(1+d)-y^(1+d)| ≤ (1+d)*|x-y| := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x : ℝ => x^(1+d)) (f':=fun x : ℝ => (1+d)*x^d)
    (fun t _ => by simpa using (hasDerivAt_rpow_const (x:=t) (Or.inr (by linarith : 1≤1+d))).hasDerivWithinAt)
    (C:=1+d) (fun t ht => by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg ht.1 _))]
      simpa using mul_le_mul_of_nonneg_left (rpow_le_one ht.1 ht.2 hd) (show 0≤1+d by linarith)) hy hx
  exact h

private lemma opposite {d x y : ℝ} (hd : 0≤d) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : -y ∈ Set.Icc (0:ℝ) 1) : |tilt d x-tilt d y| ≤ (1+d)*|x-y| := by
  have hs (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : tilt d z ≤ z := by
    have hh := rpow_le_one hz.1 hz.2 hd
    simpa [tilt,abs_of_nonneg hz.1] using mul_le_mul_of_nonneg_left hh hz.1
  have h := abs_sub (tilt d x) (tilt d y)
  rw [abs_of_nonneg (show 0≤tilt d x from mul_nonneg hx.1 (rpow_nonneg (abs_nonneg _) _)),
    ← neg_neg y,neg_tilt d (-y),abs_neg,abs_of_nonneg (show 0≤tilt d (-y) from
      mul_nonneg hy.1 (rpow_nonneg (abs_nonneg _) _))] at h
  rw [neg_tilt,neg_neg] at h
  rw [abs_of_nonneg (by linarith only [hx.1,hy.1] : 0≤x-y)]
  have hn := hs (-y) hy
  rw [neg_tilt] at hn
  nlinarith only [h,hs x hx,hn,mul_nonneg hd (by linarith only [hx.1,hy.1] : 0≤x-y)]

theorem lipschitz {d x y : ℝ} (hd : 0≤d) (hx : |x|≤1) (hy : |y|≤1) :
    |tilt d x-tilt d y| ≤ (1+d)*|x-y| := by
  rcases le_total 0 x with h₁ | h₁ <;> rcases le_total 0 y with h₂ | h₂
  · rw [pos_tilt hd h₁,pos_tilt hd h₂]
    exact power_lip hd ⟨h₁,(le_abs_self _).trans hx⟩ ⟨h₂,(le_abs_self _).trans hy⟩
  · exact opposite hd ⟨h₁,(le_abs_self _).trans hx⟩ ⟨by linarith,(neg_le_abs _).trans hy⟩
  · rw [abs_sub_comm (tilt d x),abs_sub_comm x]
    exact opposite hd ⟨h₂,(le_abs_self _).trans hy⟩ ⟨by linarith,(neg_le_abs _).trans hx⟩
  · have h := power_lip hd (x:=-x) (y:=-y) ⟨by linarith,(neg_le_abs _).trans hx⟩
      ⟨by linarith,(neg_le_abs _).trans hy⟩
    rw [← pos_tilt hd (neg_nonneg.mpr h₁),← pos_tilt hd (neg_nonneg.mpr h₂),neg_tilt,neg_tilt,
      neg_sub_neg,neg_sub_neg,abs_sub_comm,abs_sub_comm y] at h
    exact h

theorem unit_value {p : ℕ} (hp : 0<p) (h : ℕ) : |value p h|≤1 := by
  rw [value,abs_div,abs_of_pos (Nat.cast_pos.mpr hp : (0:ℝ)<p),(div_le_iff₀ (Nat.cast_pos.mpr hp)),one_mul]
  unfold S'
  rw [Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,abs_pow,abs_neg,abs_one,one_pow,sum_const,
    nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast Nat.sub_le p 1

#print axioms lipschitz
#print axioms unit_value
end Arxiv.«2501.03234».ThetaSignedHardyPower
