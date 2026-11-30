import SubprimeFactorGapObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A growing box of rays admits the same rough factor outside the upper tail -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Filter Real
open scoped Topology

private theorem growth_cutoff {v : ℝ} (hv : v<1) :
    ∀ᶠ Y : ℝ in atTop, 4*Y^v < Y := by
  have growth := tendsto_rpow_atTop (by linarith : 0<1-v)
  filter_upwards [eventually_gt_atTop (0:ℝ), growth.eventually_gt_atTop 4] with Y yp large
  have h := mul_lt_mul_of_pos_left large (rpow_pos_of_pos yp v)
  rw [←rpow_add yp,show v+(1-v)=1 by ring,rpow_one] at h
  linarith

theorem admissible_away_from_tail {a u : ℝ} (an : 0≤a)
    (margin : a+u*log 2<1) :
    ∀ᶠ X : ℕ in atTop, ∀ M g : ℕ, 0<M →
      (M:ℝ)≤exp ((log X)^a) → X<g*g →
      (g.primeFactorsList.length:ℝ) ≤ u*log (log X) → AdmitsSplit (2*M) g := by
  have ltop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ltop.eventually_ge_atTop 1,
    ltop.eventually (growth_cutoff margin)] with X xp yl small M g mp size big few
  let Y := log (X:ℝ)
  change 1≤Y at yl
  change 4*Y^(a+u*log 2)<Y at small
  have gp : 0<g := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [z] at big
  have gr : 0<(g:ℝ) := by exact_mod_cast gp
  have mr : 0<(M:ℝ) := by exact_mod_cast mp
  have yp : 0<Y := by linarith
  have coef : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have unit : 1≤Y^a := one_le_rpow yl an
  have lg := log_le_log mr size
  rw [log_exp] at lg
  have lT : log ((2*M:ℕ):ℝ) ≤ 2*Y^a := by
    push_cast
    rw [log_mul (by norm_num) mr.ne']
    have two := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    change log (M:ℝ) ≤ Y^a at lg
    linarith
  have expo : (2:ℝ)^g.primeFactorsList.length ≤ Y^(u*log 2) := by
    rw [←rpow_natCast,rpow_def_of_pos (by norm_num : (0:ℝ)<2), rpow_def_of_pos yp,exp_le_exp]
    change _ ≤ u*log Y at few
    have h := mul_le_mul_of_nonneg_left few coef
    nlinarith only [h]
  by_contra bad
  have forcing := obstruction gp bad
  have less : g ≤ (2*M)^(2^g.primeFactorsList.length) :=
    (Nat.le_mul_of_pos_left _ (by omega : 0<2*M)).trans forcing
  have logb := log_le_log gr
    (show (g:ℝ) ≤ ((((2*M)^(2^g.primeFactorsList.length)):ℕ):ℝ) by exact_mod_cast less)
  rw [Nat.cast_pow,log_pow] at logb
  have cap := mul_le_mul expo lT
    (log_natCast_nonneg (2*M)) (rpow_pos_of_pos yp _).le
  push_cast at logb
  push_cast at cap
  have upper : log (g:ℝ) ≤ 2*Y^(a+u*log 2) := by
    rw [rpow_add yp]
    nlinarith only [logb,cap]
  have lower := log_lt_log (show 0<(X:ℝ) by exact_mod_cast (show 0<X by omega))
    (show (X:ℝ)<(g:ℝ)*g by exact_mod_cast big)
  rw [log_mul gr.ne' gr.ne'] at lower
  change Y<_ at lower
  linarith

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.admissible_away_from_tail
