import Erdos478AdaptiveStakeProducts
import Erdos478PrimePrefixCrossings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Binary relative entropy and a Gaussian rate for shortfalls at any
selected prefix, with ordinary density taken over the observation primes. -/

namespace Erdos478.StoppedGaps
open Finset Filter Topology GapTail GapSieve GapDensity RootMoments
open scoped Classical
noncomputable section

def binaryRate (a : ℝ) := (a*Real.log a+(2-a)*Real.log (2-a))/2

def optimalTilt (a : ℝ) := (Real.log (2-a)-Real.log a)/2

theorem optimal_nonnegative {a : ℝ} (pa : 0<a) (h : a≤1) : 0≤optimalTilt a :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log pa (by linarith))) (by norm_num)

private theorem entropy_tangent (x : ℝ) (pos : 0<x) : x-1≤x*Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at h
  have g := mul_le_mul_of_nonneg_left h pos.le
  rw [mul_sub,mul_inv_cancel₀ pos.ne',mul_one] at g
  linarith

theorem binary_nonnegative {a : ℝ} (pa : 0<a) (h : a≤1) : 0≤binaryRate a := by
  dsimp [binaryRate]
  linarith [entropy_tangent a pa,entropy_tangent (2-a) (by linarith)]

theorem optimal_rate {a : ℝ} (pa : 0<a) (h : a≤1) : tiltRate a (optimalTilt a)=binaryRate a := by
  have pp : 0<2-a := by linarith
  have sq : (Real.exp (-optimalTilt a))^2=a/(2-a) := by
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-optimalTilt a)=Real.log a-Real.log (2-a) by
      dsimp [optimalTilt]; ring,Real.exp_sub,Real.exp_log pa,Real.exp_log pp]
  have hb : base (Real.exp (-optimalTilt a))=(2-a)⁻¹ := by
    unfold base
    rw [sq]
    field_simp [pp.ne']
    ring
  rw [tiltRate,hb,Real.log_inv]
  dsimp [optimalTilt,binaryRate]
  ring

theorem gaussian_rate (δ : ℝ) : δ^2/2 ≤ tiltRate (1-δ) δ := by
  have ident : base (Real.exp (-δ))=Real.exp (-δ)*Real.cosh δ := by
    rw [Real.cosh_eq,base]
    simp only [Real.exp_neg]
    field_simp
  have upper : base (Real.exp (-δ)) ≤ Real.exp (-δ+δ^2/2) := by
    rw [ident,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq δ) (Real.exp_pos _).le
  have logle := Real.log_le_log (base_positive _) upper
  rw [Real.log_exp] at logle
  dsimp [tiltRate]
  linarith

theorem shortfall_frequency (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (ord : ordered f T) (obs : ∀ i<T, obstructed (f i).val)
    (q : Selection) (pred : selectedOnPast q) {a t d : ℝ} (ht : 0≤t) (hd : 0≤d)
    (rate : d≤tiltRate a t) (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (fun p => shortfall q a m (endpointHistory f p) T) <
      Real.exp (-d*m)+ε := by
  let B := Real.exp (tiltRate a t*m)
  let z := selectedStake q t
  have tend := crossing_limit pit f T B z (selected_predictable pred t)
  have bound := crossing_bound f T ord obs z (selected_predictable pred t) (selected_legal q ht)
    (B:=B) (Real.exp_pos _)
  have cost : 1/B ≤ Real.exp (-d*m) := by
    rw [one_div,show B=Real.exp (tiltRate a t*m) from rfl,←Real.exp_neg,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) m)]
  filter_upwards [tend.eventually_lt_const (lt_of_le_of_lt (bound.trans cost)
    (lt_add_of_pos_right _ he))] with X hX
  apply lt_of_le_of_lt _ hX
  unfold fraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨prime,hit⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨prime,shortfall_crosses q ht (hd.trans rate) hit⟩

theorem entropy_prefix_frequency (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (ord : ordered f T) (obs : ∀ i<T, obstructed (f i).val)
    (q : Selection) (pred : selectedOnPast q) {a : ℝ} (pa : 0<a) (ha : a≤1)
    (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (fun p => shortfall q a m (endpointHistory f p) T) <
      Real.exp (-binaryRate a*m)+ε :=
  shortfall_frequency pit f T ord obs q pred (optimal_nonnegative pa ha) (binary_nonnegative pa ha)
    (optimal_rate pa ha).ge m he

theorem gaussian_prefix_frequency (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (ord : ordered f T) (obs : ∀ i<T, obstructed (f i).val)
    (q : Selection) (pred : selectedOnPast q) {δ : ℝ} (hd : 0≤δ) (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (fun p => shortfall q (1-δ) m (endpointHistory f p) T) <
      Real.exp (-(δ^2/2)*m)+ε :=
  shortfall_frequency pit f T ord obs q pred hd (by positivity) (gaussian_rate δ) m he

#print axioms binaryRate
#print axioms optimalTilt
#print axioms optimal_nonnegative
#print axioms binary_nonnegative
#print axioms optimal_rate
#print axioms gaussian_rate
#print axioms shortfall_frequency
#print axioms entropy_prefix_frequency
#print axioms gaussian_prefix_frequency
end
end Erdos478.StoppedGaps
