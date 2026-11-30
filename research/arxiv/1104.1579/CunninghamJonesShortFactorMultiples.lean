import CunninghamJonesShortBinaryOrders
import Mathlib.Data.Nat.Factorization.Basic

/-! Few integers have a large prime divisor with a short binary order. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

def weakPrimes (h X : ℕ) := (Nat.primesLE X).filter fun q =>
  Odd q ∧ 2^(3*h)<q ∧ orderOf (2:ZMod q)<2^h

def exceptionalMultiples (h X : ℕ) := (weakPrimes h X).biUnion fun q =>
    (range (X+1)).filter fun n => n≠0 ∧ q∣n

theorem short_factor_multiples (h X : ℕ) : 2^h*(exceptionalMultiples h X).card≤X := by
  let S := weakPrimes h X
  let D := 2^h
  have dp : 0<D := by dsimp [D];positivity
  have weak (q : ℕ) (hq : q∈S) := (mem_filter.mp hq).2
  have count : S.card≤D^2 := by
    simpa using weighted_short_orders S 1 D (fun q hq =>
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hq).1,(weak q hq).1,
        (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).two_le,(weak q hq).2.2.le⟩)
  have cub : D^3=2^(3*h) := by dsimp [D];rw [←pow_mul];congr 1;ring
  have term (q : ℕ) (hq : q∈S) :
      ((range (X+1)).filter fun n => n≠0 ∧ q∣n).card≤X/(D^3) := by
    rw [Nat.card_multiples']
    apply Nat.div_le_div_left (by rw [cub];exact (weak q hq).2.1.le) (by positivity)
  have agg : (exceptionalMultiples h X).card≤D^2*(X/D^3) := by
    have pack := (card_biUnion_le (s:=S) (t:=fun q => (range (X+1)).filter fun n => n≠0 ∧ q∣n)).trans
      (sum_le_sum term)
    rw [sum_const,nsmul_eq_mul] at pack
    exact pack.trans (Nat.mul_le_mul_right _ count)
  change D*_≤X
  calc
    _ ≤ D*(D^2*(X/D^3)) := Nat.mul_le_mul_left _ agg
    _ = (X/D^3)*D^3 := by ring
    _ ≤ X := Nat.div_mul_le_self _ _

#print axioms short_factor_multiples
end
end CunninghamChain.JonesFactorCounting
