import WallLucasTraceDivisibility
import LucasFibonacciProgressionDivisors
import Mathlib.Data.Nat.Factorization.Basic

/-! Exact counts for the prime-square Lucas trace test on every translated index interval. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Finset Arxiv.«2211.10788»

def multiples (A H d : ℕ) : Finset ℕ := (Ioc A (A + H)).filter (fun m => d ∣ m)

def hits (p A H : ℕ) : Finset ℕ := (Ioc A (A + H)).filter (fun m =>
  lucasNumber (p * m) ≡ lucasNumber m [ZMOD (p : ℤ)^2])

def floorDifference (A H d : ℕ) : ℕ := (A + H) / d - A / d

theorem card_multiples (A H d : ℕ) : (multiples A H d).card = floorDifference A H d := by
  have part : multiples 0 A d ∪ multiples A H d = multiples 0 (A + H) d := by
    ext m
    simp only [multiples, zero_add, mem_union, mem_filter, mem_Ioc]
    omega
  have dis : Disjoint (multiples 0 A d) (multiples A H d) := by
    rw [disjoint_left]
    intro m hm hm'
    have h₁ := (mem_Ioc.mp (mem_filter.mp hm).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hm').1).1
    omega
  have h := congrArg card part
  rw [card_union_of_disjoint dis] at h
  have zero (n : ℕ) : (multiples 0 n d).card = n / d := by
    simpa only [multiples, zero_add] using Nat.Ioc_filter_dvd_card_eq_div n d
  rw [zero, zero] at h
  unfold floorDifference
  omega

theorem card_hits_special {p : ℕ} (hw : IsWallSunSunPrime p) (ho : Odd p) (A H : ℕ) :
    (hits p A H).card = H := by
  have eq : hits p A H = Ioc A (A + H) := by
    ext m
    simp [hits, prime_square_test hw.prime ho, hw]
  simp [eq, Nat.card_Ioc]

theorem card_hits_ordinary {p : ℕ} [Fact p.Prime] (ho : Odd p) (hw : ¬ IsWallSunSunPrime p)
    (A H : ℕ) :
    let z := fibonacciStepRank p 1
    (hits p A H).card + floorDifference A H (p.lcm z) =
      floorDifference A H p + floorDifference A H z := by
  let z := fibonacciStepRank p 1
  have rank (m : ℕ) : z ∣ m ↔ p ∣ Nat.fib m := by simpa [z] using fibonacciStepRank_dvd_iff p 1 m
  have un : multiples A H p ∪ multiples A H z = hits p A H := by
    ext m
    simp only [hits, multiples, mem_filter, mem_union, prime_square_test Fact.out ho, hw,
      false_or, ← rank]
    tauto
  have inter : multiples A H p ∩ multiples A H z = multiples A H (p.lcm z) := by
    ext m
    simp [multiples, Nat.lcm_dvd_iff, and_left_comm, and_assoc]
  have h := card_union_add_card_inter (multiples A H p) (multiples A H z)
  rw [un, inter, card_multiples, card_multiples, card_multiples] at h
  exact h

#print axioms WallSunSun.TraceCounts.card_multiples
#print axioms WallSunSun.TraceCounts.card_hits_special
#print axioms WallSunSun.TraceCounts.card_hits_ordinary

end WallSunSun.TraceCounts
