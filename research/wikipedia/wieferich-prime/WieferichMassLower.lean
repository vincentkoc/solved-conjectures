import WieferichBaseVariance
import HosoyaPrimeHarmonicBounds

/-! A lower bound of coefficient one for the expected number of prime detectors. -/
namespace WieferichPrime.BaseDensity
open Finset Real

theorem weight_eq {p : ℕ} (hp : p.Prime) : weight p = ((p:ℝ)-1)/(p:ℝ)^2 := by
  simp [weight,lifts_card hp,Nat.cast_sub hp.one_lt.le]

private theorem reciprocal_sum (n : ℕ) :
    (∑ j ∈ range n, (1/((j:ℝ)+1)-1/((j:ℝ)+2))) = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem mass_lower {Y : ℕ} (hY : 1 ≤ Y) :
    log (log ((Y:ℝ)+1)) ≤ mass Y.primesLE + 3 := by
  let S := Y.primesLE
  let f (p : ℕ) := 1/((p:ℝ)+1)-1/((p:ℝ)+2)
  have hs : ∑ p ∈ S, f p ≤ 1 := by
    calc _ ≤ ∑ j ∈ range (Y+1), f j := by
           apply sum_le_sum_of_subset_of_nonneg
           · intro p hp
             exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
           · intro p _ _
             dsimp [f]
             exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
         _ ≤ 1 := by rw [show (∑ j ∈ range (Y+1), f j) = _ from reciprocal_sum (Y+1)]; exact sub_le_self _ (by positivity)
  have comp : ∑ p ∈ S, 1/((p:ℝ)+1) ≤ ∑ p ∈ S, (weight p + f p) := by
    apply sum_le_sum
    intro p hp
    have prime := (Nat.mem_primesLE.mp hp).2
    have two : (2:ℝ) ≤ p := by exact_mod_cast prime.two_le
    rw [weight_eq prime]
    dsimp [f]
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  have low := Arxiv.«2211.10788».DivisorWindows.log_log_le_prime_weight hY
  change log (log ((Y:ℝ)+1)) ≤ (∑ p ∈ S, 1/((p:ℝ)+1))+2 at low
  rw [sum_add_distrib] at comp
  change _ ≤ (∑ p ∈ S, weight p)+3
  linarith

theorem classes_bound (Y : ℕ) : classes Y.primesLE ≤ (Y:ℝ)^2 := by
  unfold classes
  calc _ ≤ ∑ _p ∈ Y.primesLE, (Y:ℝ) := by
         apply sum_le_sum
         intro p hp
         rw [lifts_card (Nat.mem_primesLE.mp hp).2]
         exact_mod_cast ((Nat.sub_le p 1).trans (Nat.mem_primesLE.mp hp).1)
       _ = (Y.primesLE.card : ℝ)*Y := by simp
       _ ≤ _ := by
         have sub : Y.primesLE ⊆ Icc 1 Y := fun p hp =>
           mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_lt.le,(Nat.mem_primesLE.mp hp).1⟩
         have hcard : (Y.primesLE.card:ℝ) ≤ Y := by exact_mod_cast (show Y.primesLE.card ≤ Y by
           simpa using card_le_card sub)
         rw [pow_two]
         exact mul_le_mul_of_nonneg_right hcard (by positivity)

#print axioms WieferichPrime.BaseDensity.mass_lower
#print axioms WieferichPrime.BaseDensity.classes_bound
end WieferichPrime.BaseDensity
