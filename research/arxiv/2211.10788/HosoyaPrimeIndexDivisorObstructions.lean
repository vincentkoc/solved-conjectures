import HosoyaPrimeIndexSymmetricTests
import HosoyaCompanionNormDefect

/-! A prime-index divisor outside a finite explicit set passes both directions of
every selected prime-power test and the negative-eleven quadratic character. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset DicksonModels Erdos478 Erdos478.FrobeniusCounts

theorem negative_eleven_at_odd_hit {n p : ℕ} (odd : Odd n) (hit : p ∣ lucasFibonacciSum n) :
    IsSquare (-11:ZMod p) := by
  have e := congrArg (Int.castRingHom (ZMod p)) (CompanionPrimeTests.upper_norm n)
  unfold CompanionPrimeTests.norm at e
  simp only [map_sub,map_pow,map_mul,map_neg,map_ofNat,Int.coe_castRingHom,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff ..).mpr hit,zero_mul,zero_pow (by decide : 2≠0),sub_zero,
    odd.neg_one_pow,mul_neg_one] at e
  exact ⟨lucasFibonacciSum (n+1),by simpa only [pow_two] using e.symm⟩

def primeIndexDivisor (p : ℕ) : Prop := ∃ n : ℕ, n.Prime ∧ p ∣ lucasFibonacciSum n

def exceptionCutoff (s : Finset Nat.Primes) : ℕ := 11+lucasFibonacciSum 2+∑ l∈s,lucasFibonacciSum l.val

theorem beyond_cutoff {s : Finset Nat.Primes} {p q : ℕ} (large : exceptionCutoff s < p)
    (hq : q.Prime) (hit : p ∣ lucasFibonacciSum q) :
    11<p ∧ Odd q ∧ ∀ l∈s, q.Coprime l.val := by
  have val_pos : 0 < lucasFibonacciSum q := by
    have hf : 0 < Nat.fib (q+2) := Nat.fib_pos.mpr (by omega)
    unfold lucasFibonacciSum;omega
  have lower := Nat.le_of_dvd val_pos hit
  unfold exceptionCutoff at large
  refine ⟨by omega,hq.odd_of_ne_two ?_,?_⟩
  · rintro rfl;omega
  · intro l hl
    apply (Nat.coprime_primes hq l.property).mpr
    rintro rfl
    have le := Finset.single_le_sum (fun (i : Nat.Primes) (_ : i∈s) => Nat.zero_le (lucasFibonacciSum i.val)) hl
    omega

theorem all_prime_power_tests {s : Finset Nat.Primes} {p : ℕ} [Fact p.Prime]
    (large : exceptionCutoff s < p) (divisor : primeIndexDivisor p) :
    IsSquare (-11:ZMod p) ∧ ∀ l∈s, ∀ e : ℕ,
      ((0<primeRoots (model ℤ (l.val^e) false) p) ↔ 0<primeRoots (model ℤ (l.val^e) true) p) := by
  obtain ⟨q,hq,hit⟩ := divisor
  obtain ⟨hp,odd,cop⟩ := beyond_cutoff large hq hit
  exact ⟨negative_eleven_at_odd_hit odd hit,fun l hl e =>
    symmetric_root_test hp (pow_pos l.property.pos e) ((cop l hl).pow_right _) hit⟩

#print axioms negative_eleven_at_odd_hit
#print axioms beyond_cutoff
#print axioms all_prime_power_tests
end Arxiv.«2211.10788».AlmostPrimeSupport
