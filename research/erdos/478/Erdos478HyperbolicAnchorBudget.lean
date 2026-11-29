import Erdos478ReciprocalGapValuation
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Summing the reciprocal-gap certificate over every admissible rational denominator. -/
namespace Erdos478.AnchoredMass
open Finset Real
noncomputable section

def denominatorMass (p T b : ℕ) : ℝ :=
  ∑ k∈Icc 2 (T/b),∑ x∈numerators T,gapWeight p k b x

def anchorMass (p T Q : ℕ) : ℝ :=
  ∑ b∈Icc 1 (min T Q),denominatorMass p T b

theorem denominator_nonneg (p T b : ℕ) : 0≤denominatorMass p T b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => gap_weight_nonneg ..

theorem anchor_nonneg (p T Q : ℕ) : 0≤anchorMass p T Q :=
  sum_nonneg fun _ _ => denominator_nonneg ..

theorem denominator_cost (P : Finset ℕ) (T : ℕ) {b : ℕ} (hb : 0<b) :
    ∑ p∈P,denominatorMass p T b*log p ≤ ((T:ℝ)/b)*((4*T+1)*log (6*((T:ℝ)+1))) := by
  let L := log (6*((T:ℝ)+1))
  have lp : 0≤L := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) T])
  have row (k : ℕ) (hk : k∈Icc 2 (T/b)) :
      (∑ p∈P,∑ x∈numerators T,gapWeight p k b x*log p)≤(4*(T:ℝ)+1)*L := by
    rw [sum_comm]
    have fit : b*k≤T := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hb).mp (mem_Icc.mp hk).2
    have bounds := sum_le_sum (s:=numerators T) (fun x hx => one_gap_prime_cost P (mem_Icc.mp hk).1 hb fit (x:=x) hx)
    simpa only [sum_const,nsmul_eq_mul,numerator_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,L] using bounds
  unfold denominatorMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply (sum_le_sum row).trans
  simp only [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) lp)
  have smaller : (Icc 2 (T/b)).card≤T/b := by generalize T/b=m;rw [Nat.card_Icc];omega
  have scaled := Nat.mul_le_mul_right b smaller
  have bounded := scaled.trans (Nat.div_mul_le_self T b)
  exact (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast bounded)

theorem hyperbolic_cost (P : Finset ℕ) (T Q : ℕ) :
    ∑ p∈P,anchorMass p T Q*log p≤
      (T:ℝ)*(4*T+1)*log (6*((T:ℝ)+1))*(1+log (min T Q:ℕ)) := by
  let B := min T Q
  let A := (T:ℝ)*(4*T+1)*log (6*((T:ℝ)+1))
  have pos : 0≤A := by dsimp only [A];apply mul_nonneg (by positivity) (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) T]))
  have row (b : ℕ) (hb : b∈Icc 1 B) : (∑ p∈P,denominatorMass p T b*log p)≤A*(b:ℝ)⁻¹ := by
    apply (denominator_cost P T (mem_Icc.mp hb).1).trans_eq
    dsimp only [A];ring
  unfold anchorMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply (sum_le_sum row).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ pos
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log B

#print axioms denominatorMass
#print axioms anchorMass
#print axioms denominator_nonneg
#print axioms anchor_nonneg
#print axioms denominator_cost
#print axioms hyperbolic_cost
end
end Erdos478.AnchoredMass
