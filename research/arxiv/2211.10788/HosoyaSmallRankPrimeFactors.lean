import HosoyaSplitCoindexEquivalence
import HosoyaIndexTailFactors

/-! A large prime factor of the Fibonacci coindex forces the seed prime
to divide a short Fibonacci product. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset DicksonDivisors IndexDivisors
open scoped Classical
noncomputable section

def rankFactors (R : ℕ) := (Icc 1 R).biUnion fun m => (Nat.fib m).primeFactors

theorem rankFactors_card (R : ℕ) : (rankFactors R).card ≤ R^2 := by
  calc
    _ ≤ ∑ m∈Icc 1 R, (Nat.fib m).primeFactors.card := card_biUnion_le
    _ ≤ ∑ _m∈Icc 1 R,R := by
      apply sum_le_sum
      intro m hm
      have bounds := mem_Icc.mp hm
      have h := factor_card_weight (h:=1) (Nat.fib_pos.mpr bounds.1) (fib_le_two_pow m)
        (Nat.fib m).primeFactors (Subset.refl _) (fun p hp => by simpa using (Nat.prime_of_mem_primeFactors hp).two_le)
      simpa using (show 1 * (Nat.fib m).primeFactors.card ≤ R from h.trans bounds.2)
    _ = _ := by simp [Nat.card_Icc,pow_two]

theorem mem_rankFactors_of_small {p R : ℕ} (pr : p.Prime) [Fact p.Prime]
    (small : fibonacciStepRank p 1 ≤ R) : p∈rankFactors R := by
  let r := fibonacciStepRank p 1
  have h : 0<r ∧ p∣Nat.fib (1*r) := Nat.find_spec (p:=fun n => 0<n ∧ p∣Nat.fib (1*n)) _
  exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨h.1,small⟩,Nat.mem_primeFactors.mpr
    ⟨pr,by simpa using h.2,(Nat.fib_pos.mpr h.1).ne'⟩⟩

theorem rank_le_quotient {p q : ℕ} [Fact p.Prime] (L : Logs p) (large : 11<p)
    (d : q∣coindex p) : fibonacciStepRank p 1 ≤ (p-1)/q := by
  rw [L.coindex_eq large] at d
  have o := L.order_rank large
  rw [←Units.val_pow_eq_pow_val,orderOf_units,orderOf_pow,←orderOf_units,L.order] at o
  rw [←o]
  exact Nat.div_le_div_left (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) d)
    (Nat.pos_of_dvd_of_pos d (Nat.gcd_pos_of_pos_left _ (by omega)))

#print axioms rankFactors_card
#print axioms mem_rankFactors_of_small
#print axioms rank_le_quotient
end
end Arxiv.«2211.10788».HosoyaSplitDensity
