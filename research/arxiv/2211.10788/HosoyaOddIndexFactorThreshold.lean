import LucasFibonacciOddAlmostPrimeModuli

/-! At a specified signed odd index, the least cofinal factor budget is exact. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open CongruenceClosure AlmostPrimeClosure
open scoped ArithmeticFunction.Omega

theorem factor_threshold {w : ℤ} (ow : Odd w) {y : ℕ} (value : signed w=y)
    (k : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∀ K : ℕ, ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum n ≡ y [MOD p]) ↔ Ω w.natAbs<k := by
  constructor
  · intro all
    obtain ⟨B,bound⟩ := finite.bddAbove
    obtain ⟨p,large,pr,read⟩ := reader_for_signed_index ow B
    obtain ⟨n,proper,odd,weight,hit⟩ := all p pr (fun h => large.not_ge (bound h)) w.natAbs
    have eq : (lucasFibonacciSum n:ZMod p)=signed w := by
      rw [value]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr hit
    exact (factors_lt_of_proper_dvd weight.1 (read n odd eq) proper).trans_eq weight.2
  · intro budget p pr _ K
    exact spare_factor_hit ow budget value p pr.pos K

/-- At upper index 3^e the cofinal congruence tests distinguish every consecutive pair
of factor budgets, after arbitrary finite omissions of test primes. -/
theorem threshold_at_three_power (e k : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∀ K : ℕ, ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum n ≡ lucasFibonacciSum (3^e) [MOD p]) ↔ e<k := by
  have odd : Odd ((3^e:ℕ):ℤ) := by exact_mod_cast (show Odd (3^e:ℕ) from (by decide : Odd (3:ℕ)).pow)
  simpa only [Int.natAbs_natCast,ArithmeticFunction.cardFactors_apply_prime_pow (by decide : Nat.Prime 3)]
    using factor_threshold odd (signed_nat (3^e)) k T finite

theorem thirty_one_threshold (k : ℕ) (T : Set ℕ) (finite : T.Finite) :
    Nat.Prime 31 ∧ (¬∃ j,31=lucasFibonacciSum j) ∧
    ((∀ p : ℕ, p.Prime → p∉T → ∀ K : ℕ, ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum n ≡ 31 [MOD p]) ↔ 1<k) := by
  have prime := false_positive_primes 31 (by decide)
  refine ⟨prime.1,prime.2.2,?_⟩
  have eq := factor_threshold (w:= -7) (by decide) (y:=31) (by decide) k T finite
  simpa only [show ArithmeticFunction.cardFactors (Int.natAbs (-7))=1 from
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr (by decide)] using eq

#print axioms factor_threshold
#print axioms threshold_at_three_power
#print axioms thirty_one_threshold
end Arxiv.«2211.10788».OddIndexReaders
