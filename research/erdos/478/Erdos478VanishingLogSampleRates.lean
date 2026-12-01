import Erdos478LogarithmicFactorialReadout
import Erdos478SparseObservationFrames

/-! Tie the smoothing degree to the natural logarithm of the modulus.
A sampling schedule with s(p) log p tending to infinity can use any
divergence rate; neither the degree nor the precision uses factorial data. -/
namespace Erdos478.BinomialReadout
open Filter ThinnedImages
open scoped Topology

def degree (p : ℕ) := Nat.log 1024 (frame p)
noncomputable def accuracy (s : ℕ → ℝ) (p : ℕ) := ⌊s p*(degree p:ℝ)⌋₊

theorem degree_fits {p : ℕ} (hp : 2≤p) : threshold (degree p)≤frame p :=
  Nat.pow_log_le_self _ (Nat.sqrt_pos.mpr (by omega : 0<p-1)).ne'

theorem degree_upper {p : ℕ} (hp : 0<p) : p≤1024^(2*(degree p+1)) := by
  have up := Nat.lt_succ_sqrt' (p-1)
  change p-1<(frame p+1)^2 at up
  have lg := Nat.lt_pow_succ_log_self (by decide : 1<1024) (frame p)
  have next : frame p+1≤1024^(degree p+1) := lg
  exact (show p≤(frame p+1)^2 by omega).trans ((Nat.pow_le_pow_left next 2).trans_eq (by rw [←pow_mul,Nat.mul_comm]))

theorem log_budget {p : ℕ} (hp : 0<p) : Real.log p≤(2*Real.log 1024)*((degree p:ℝ)+1) := by
  have h : (p:ℝ)≤(1024:ℝ)^(2*(degree p+1)) := by exact_mod_cast degree_upper hp
  have b := Real.log_le_log (by exact_mod_cast hp) h
  rw [Real.log_pow] at b
  push_cast at b
  linarith

theorem accuracy_grows {L : Filter ℕ} (base : L≤atTop) {s : ℕ → ℝ}
    (range : ∀ᶠ p in L,0≤s p ∧ s p≤1/2) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop) :
    Tendsto (accuracy s) L atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply tendsto_atTop.mpr
  intro a
  let c := 2*Real.log 1024
  have cp : 0<c := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  filter_upwards [(eventually_ge_atTop 1).filter_mono base,range,signal.eventually_ge_atTop (c*(a+1))] with p pos hr h
  have budget : Real.log p≤c*((degree p:ℝ)+1) := log_budget pos
  have mul := mul_le_mul_of_nonneg_left budget hr.1
  have le : c*a≤c*(s p*degree p) := by nlinarith [mul_le_mul_of_nonneg_left (show s p≤1 by linarith [hr.2]) cp.le]
  exact (mul_le_mul_iff_right₀ cp).mp le

theorem accuracy_fits {s : ℕ → ℝ} {p : ℕ} (lo : 0≤s p) (hi : s p≤1/2) (pos : 0<accuracy s p) :
    2*accuracy s p≤degree p ∧ rate (degree p) (accuracy s p)≤s p := by
  have h : (accuracy s p:ℝ)≤s p*(degree p:ℝ) := Nat.floor_le (mul_nonneg lo (Nat.cast_nonneg _))
  have dk : 0<(degree p:ℝ) := by
    have m : 0<(accuracy s p:ℝ) := by exact_mod_cast pos
    by_contra! nonpos
    nlinarith [mul_nonpos_of_nonneg_of_nonpos lo nonpos]
  constructor
  · exact_mod_cast (show 2*(accuracy s p:ℝ)≤degree p by nlinarith [mul_le_mul_of_nonneg_right hi dk.le])
  · exact (div_le_iff₀ dk).mpr h

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.degree
#print axioms Erdos478.BinomialReadout.accuracy
#print axioms Erdos478.BinomialReadout.degree_fits
#print axioms Erdos478.BinomialReadout.degree_upper
#print axioms Erdos478.BinomialReadout.log_budget
#print axioms Erdos478.BinomialReadout.accuracy_grows
#print axioms Erdos478.BinomialReadout.accuracy_fits
