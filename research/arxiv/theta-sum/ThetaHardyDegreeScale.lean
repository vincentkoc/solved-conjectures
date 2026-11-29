import ThetaHardyCrossoverQuadrature
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A bound for every odd prime and degree, with the crossover parameter k/p^d. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyDegreeScale
open ThetaHardyCrossoverRows ThetaHardyCrossoverQuadrature ThetaHardyBinomialResidual ThetaDiagonalConstant

def ratio (d : ℝ) (k p : ℕ) := (k:ℝ)/(p:ℝ)^d
def powerCost (d : ℝ) := (1/d)^(1/d)
def mainTerm (d : ℝ) (k p : ℕ) := log (ratio d k p)/(2*d)-diagonalConstant

lemma log_ratio {d : ℝ} (hd : 0<d) {k p : ℕ} (hk : 0<k) (hp : 0<p) :
    mainTerm d k p=log k/(2*d)-log p/2-diagonalConstant := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  rw [mainTerm,ratio,log_div kp.ne' (rpow_pos_of_pos pp d).ne',log_rpow pp]
  field_simp

lemma power_ratio {d : ℝ} (hd : 0<d) {k p : ℕ} (hp : 0<p) :
    (ratio d k p)^(-(1/d))=(p:ℝ)*(k:ℝ)^(-(1/d)) := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  rw [ratio,div_rpow (Nat.cast_nonneg k) (rpow_pos_of_pos pp d).le,←rpow_mul pp.le,
    show d*(-(1/d))= -1 by field_simp,rpow_neg_one,div_inv_eq_mul,mul_comm]

lemma remainder {d : ℝ} (hd : 0<d) {k p : ℕ} (hk : 0<k) (hp : 0<p) :
    |missed k d p|≤powerCost d*(ratio d k p)^(-(1/d)) := by
  rw [power_ratio hd hp]
  exact (bound hd hk hp).trans_eq (by unfold powerCost;ring)

theorem finite {d : ℝ} (hd : 0<d) {k p : ℕ} [Fact p.Prime] (hk : 0<k) (hp : p%2=1) :
    -(powerCost d*(ratio d k p)^(-(1/d)))≤discrepancy k d p-mainTerm d k p ∧
    discrepancy k d p-mainTerm d k p≤1+1/(2*d)+powerCost d*(ratio d k p)^(-(1/d)) := by
  have pp := (Fact.out : p.Prime).pos
  have a := finite_bound k hd
  have b := abs_le.mp (remainder hd hk pp)
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hmin := (log_le_log kp (show (k:ℝ)≤↑(k+1) by exact_mod_cast Nat.le_succ k)).trans (log_add_one_le_harmonic k)
  have hmax := harmonic_le_one_add_log k
  have denom : 0<2*d := by positivity
  have h₁ := div_le_div_of_nonneg_right hmin denom.le
  have h₂ := div_le_div_of_nonneg_right hmax denom.le
  rw [add_div] at h₂
  unfold offset at a
  rw [identity hp,log_ratio hd hk pp]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,h₁,h₂]

#print axioms remainder
#print axioms finite
end Arxiv.«2501.03234».ThetaHardyDegreeScale
