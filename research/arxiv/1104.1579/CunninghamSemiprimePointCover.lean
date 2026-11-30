import CunninghamSemiprimeFactorCharges
import CunninghamCompanionBandCounts

/-! The pointwise cover of three or more prime factors includes repeated prime divisors. -/
namespace CunninghamChain.SemiprimeSuccessor
open Finset ThreeFactor
open scoped Classical

def threshold (a : ℕ) := 9*a-sampleExponent a

theorem point_cover {h a n : ℕ} (hh : 4≤h) (np : 0<n) (size : n≤2*h^(sampleExponent a)+1)
    (rough : ∀ q∈n.primeFactors, h^a≤q) :
    threshold a ≤ (if n.primeFactorsList.length≤2 then threshold a else 0)+
      (∑ i∈Ico a (3*a), (3*a-i)*divisorCount (band h i (i+1)) n)+
      threshold a*(∑ i∈Ico a (3*a),repeatedCount (band h i (i+1)) n) := by
  split_ifs with few
  · omega
  simp only [zero_add]
  by_cases simple : ∀ q∈n.primeFactors,q<h^(3*a) → ¬q^2∣n
  · have cmp := three_factor_charge hh np size (by omega : 3≤n.primeFactorsList.length)
    rw [charge_by_bands (by omega : 2≤h) np.ne' rough simple] at cmp
    exact cmp.trans (Nat.le_add_right ..)
  · push Not at simple
    obtain ⟨q,mem,small,square⟩ := simple
    have pr := Nat.prime_of_mem_primeFactors mem
    let i := Nat.log h q
    have lo := Nat.le_log_of_pow_le (by omega : 1<h) (rough q mem)
    have hi := Nat.log_lt_of_lt_pow pr.ne_zero small
    have inside : q∈band h i (i+1) := (mem_band (by omega : 0<h)).mpr
      ⟨pr,Nat.pow_log_le_self _ pr.ne_zero,Nat.lt_pow_succ_log_self (by omega : 1<h) _⟩
    have positive : 0<repeatedCount (band h i (i+1)) n :=
      card_pos.mpr ⟨q,mem_filter.mpr ⟨inside,square⟩⟩
    have cmp := single_le_sum (f:=fun j => repeatedCount (band h j (j+1)) n)
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨lo,hi⟩ : i∈Ico a (3*a))
    have bill := Nat.mul_le_mul_left (threshold a) (positive.trans_le cmp)
    simpa using (bill.trans (Nat.le_add_left ..))

#print axioms point_cover
end CunninghamChain.SemiprimeSuccessor
