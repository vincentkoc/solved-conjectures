import HosoyaAlmostPrimeDivisorClasses
import LucasFibonacciProgressionDivisors
import LucasFibonacciCongruenceClosure

/-! Exact occurrence and isolation of divisors on fixed-factor-count indices. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open scoped ArithmeticFunction.Omega
open CongruenceClosure ArithmeticFunction

theorem index_rank_pos (m : ℕ) [NeZero m] : 0 < fibonacciStepRank m 1 := by
  unfold fibonacciStepRank
  exact (Nat.find_spec (p:=fun t => 0<t ∧ m ∣ Nat.fib (1*t)) _).1

private theorem forward_hit {m s n : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum s)
    (le : s ≤ n) : m ∣ lucasFibonacciSum n ↔ n ≡ s [MOD fibonacciStepRank m 1] := by
  rw [show (n ≡ s [MOD fibonacciStepRank m 1]) ↔ (s ≡ n [MOD fibonacciStepRank m 1]) from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩, Nat.modEq_iff_dvd' le]
  simpa only [one_mul, Nat.add_sub_of_le le] using
    (lucasFibonacciSum_dvd_after_hit_iff hs 1 (n-s))

/-- Any one occurrence determines all occurrences, including earlier indices. -/
theorem hit_class {m s : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum s) (n : ℕ) :
    m ∣ lucasFibonacciSum n ↔ n ≡ s [MOD fibonacciStepRank m 1] := by
  by_cases le : s ≤ n
  · exact forward_hit hs le
  obtain ⟨T,tp,period⟩ := signed_forward_period m n
  let z := fibonacciStepRank m 1
  have zp := index_rank_pos m
  let j := n+z*T*s
  have big : s≤j := by
    have h := Nat.le_mul_of_pos_left s (Nat.mul_pos zp tp)
    exact h.trans (Nat.le_add_left _ _)
  have cls : j ≡ n [MOD z] := by simp [j,Nat.ModEq,Nat.add_mod,Nat.mul_mod]
  have per : j ≡ n [MOD T] := by simp [j,Nat.ModEq,Nat.add_mod,Nat.mul_mod]
  have eq := period j (by dsimp [j]; exact_mod_cast Nat.le_add_right n _) (by exact_mod_cast per)
  simp only [signed_nat,Int.cast_natCast] at eq
  have same : (m ∣ lucasFibonacciSum j) ↔ m ∣ lucasFibonacciSum n := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, eq]
  rw [← same,forward_hit hs big]
  exact ⟨fun h => cls.symm.trans h,fun h => cls.trans h⟩

def Recurring (m k : ℕ) : Prop :=
  ∀ B : ℕ, ∃ n > B, Nat.IsAlmostPrime k n ∧ m ∣ lucasFibonacciSum n

/-- Once any occurrence is known, its gcd with the Fibonacci rank fixes the entire
factor budget for recurrence. The modulus can be composite. -/
theorem recurring_at_hit {m s k : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum s) :
    Recurring m k ↔ Ω (s.gcd (fibonacciStepRank m 1)) < k := by
  simpa only [Recurring,hit_class hs] using
    (unbounded_class_iff (s:=s) (k:=k) (index_rank_pos m))

/-- When a divisor occurs at an index of exact weight k but does not recur at that
weight, this single index divides the rank and is the only possible one. -/
theorem isolated_iff {m s k : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum s)
    (weight : Nat.IsAlmostPrime k s) :
    ¬ Recurring m k ↔ s ∣ fibonacciStepRank m 1 := by
  rw [recurring_at_hit hs,not_lt,←weight.2]
  constructor
  · intro le
    have dvd := Nat.gcd_dvd_left s (fibonacciStepRank m 1)
    by_contra fail
    have lt : s.gcd (fibonacciStepRank m 1) < s := lt_of_le_of_ne
      (Nat.le_of_dvd (Nat.pos_of_ne_zero weight.1) dvd)
      (fun eq => fail (eq ▸ Nat.gcd_dvd_right s (fibonacciStepRank m 1)))
    exact (not_lt_of_ge le) (AlmostPrimeClosure.factors_lt_of_proper_dvd weight.1 dvd lt)
  · intro dv
    rw [Nat.gcd_eq_left dv]

theorem isolated_unique {m s k : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum s)
    (weight : Nat.IsAlmostPrime k s) (isolated : ¬ Recurring m k) {n : ℕ}
    (hn : m ∣ lucasFibonacciSum n) (other : Nat.IsAlmostPrime k n) : n = s := by
  have a := (isolated_iff hs weight).mp isolated
  have b := (isolated_iff hn other).mp isolated
  have eq := ((hit_class hs n).mp hn).gcd_eq
  simpa only [Nat.gcd_eq_left a,Nat.gcd_eq_left b] using eq

#print axioms index_rank_pos
#print axioms hit_class
#print axioms recurring_at_hit
#print axioms isolated_iff
#print axioms isolated_unique
end Arxiv.«2211.10788».AlmostPrimeSupport
