import ThetaHardyFlipConcentration

/-! Geometric concentration of the high-degree signed Hardy laws. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyGeometricMass
open ThetaHardyFlipConcentration ThetaHardyFlipTerms ThetaProfiniteUnits

def radius (d : ℝ) (n : ℕ) := scale (sequence n) d/4
def ratio (d : ℝ) : ℝ := (1/8 : ℝ)^(1+d)

lemma shrink {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    16*scale (sequence (n+1)) d ≤ scale (sequence n) d := by
  have hp := (prime n).pos
  have hq := (prime (n+1)).pos
  have gap : 4*sequence n < sequence (n+1) := (next_spec hp).2.1
  have hc : (4:ℝ)*(1/(sequence (n+1):ℝ)) ≤ 1/(sequence n:ℝ) := by
    have P : (0:ℝ)<sequence n := by exact_mod_cast hp
    have Q : (0:ℝ)<sequence (n+1) := by exact_mod_cast hq
    field_simp
    exact_mod_cast gap.le
  have base := rpow_le_rpow (show (0:ℝ)≤4*(1/(sequence (n+1):ℝ)) by positivity) hc (show 0≤1+d by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at base
  have coef := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤4 by norm_num) (show (2:ℝ)≤1+d by linarith)
  rw [rpow_two] at coef
  exact (mul_le_mul_of_nonneg_right (show 16≤(4:ℝ)^(1+d) by linarith) (scale_pos (prime (n+1)) d).le).trans base

theorem geometric {d : ℝ} (hd : 1 ≤ d) (t : ℝ) (n : ℕ) : mass d t (radius d n) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero =>
    simp [mass]
  | succ n ih =>
    have hp := prime (n+1)
    have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by have := three_le (n+1);omega)
    have sp := scale_pos hp d
    have h := halve hp ho hd t (radius d (n+1)) (radius d n)
      (by unfold radius;linarith only [sp]) (by unfold radius;linarith only [shrink hd n,sp])
    rw [pow_succ]
    linarith only [ih,h]

lemma explicit_radius {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    radius d 0*ratio d^n ≤ radius d n := by
  have h : ((1/3:ℝ)*(1/8:ℝ)^n) ≤ 1/(sequence n:ℝ) := by
    have P : (0:ℝ)<sequence n := by exact_mod_cast (prime n).pos
    have E : (1/8:ℝ)^n=1/(8:ℝ)^n := one_div_pow _ _
    rw [E]
    field_simp
    exact_mod_cast upper n
  have H := rpow_le_rpow (by positivity : (0:ℝ)≤(1/3:ℝ)*(1/8:ℝ)^n) h (show 0≤1+d by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity),←rpow_pow_comm (by norm_num)] at H
  change ((1/(3:ℝ))^(1+d)/4)*((1/8:ℝ)^(1+d))^n ≤ (1/(sequence n:ℝ))^(1+d)/4
  linarith only [H]

lemma explicit {d : ℝ} (hd : 1 ≤ d) (t : ℝ) (n : ℕ) : mass d t (radius d 0*ratio d^n) ≤ (1/2:ℝ)^n :=
  (mono (explicit_radius hd n) d t).trans (geometric hd t n)

#print axioms geometric
#print axioms explicit
end Arxiv.«2501.03234».ThetaHardyGeometricMass
