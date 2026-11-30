import HosoyaOddFactorIndexWitnesses
import HosoyaSignedOddPrimeTests

/-! Cofinite prime-modulus tests at odd indices with a fixed total number of prime factors. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open CongruenceClosure PrimeIndexSeparation AlmostPrimeClosure
open scoped ArithmeticFunction.Omega

def spareValue (k y : ℕ) : Prop := ∃ w : ℤ, Odd w ∧ Ω w.natAbs<k ∧ signed w=y

theorem odd_index_cutoff (k y B K : ℕ) :
    (∀ p>B, p.Prime → ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      (∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧ lucasFibonacciSum n=y) ∨ spareValue k y := by
  constructor
  · intro test
    obtain ⟨w,ow,val⟩ := signed_odd_of_prime_tests (B:=B) (y:=y) (by
      intro p large pr
      obtain ⟨n,_,o,_,h⟩ := test p large pr
      exact ⟨n,o,h⟩)
    obtain ⟨p,high,pr,read⟩ := reader_for_signed_index ow (max (max B y) (lucasFibonacciSum w.natAbs))
    obtain ⟨n,big,on,weight,hit⟩ := test p (by omega) pr
    have eq : (lucasFibonacciSum n:ZMod p)=signed w := by
      rw [val]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr hit
    have div := read n on eq
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero weight.1) div
    rcases le.eq_or_lt with same|smaller
    · exact Or.inl ⟨n,big,on,weight,hit.eq_of_lt_of_lt (same ▸ (le_max_right ..).trans_lt high) (by omega)⟩
    · exact Or.inr ⟨w,ow,(factors_lt_of_proper_dvd weight.1 div smaller).trans_eq weight.2,val⟩
  · rintro (⟨n,large,odd,weight,eq⟩|⟨w,ow,budget,val⟩) p _ pr
    · exact ⟨n,large,odd,weight,eq ▸ Nat.ModEq.refl _⟩
    · exact spare_factor_hit ow budget val p pr.pos K

theorem cofinite_odd_index_tests (k y K : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      (∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧ lucasFibonacciSum n=y) ∨ spareValue k y := by
  obtain ⟨B,bound⟩ := finite.bddAbove
  constructor
  · intro hit
    exact (odd_index_cutoff k y B K).mp (fun p big pr => hit p pr (fun h => big.not_ge (bound h)))
  · intro answer p pr _
    exact (odd_index_cutoff k y 0 K).mpr answer p pr.pos pr

theorem cofinite_cofinal_odd_indices (k y : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∀ K : ℕ, ∃ n>K, Odd n ∧ Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum n ≡ y [MOD p]) ↔ spareValue k y := by
  constructor
  · intro test
    rcases (cofinite_odd_index_tests k y (y+5) T finite).mp (fun p pr out => test p pr out _) with
      ⟨n,large,_,_,val⟩|ans
    · have small := Nat.le_fib_self (n:=n) (by omega)
      unfold lucasFibonacciSum at val
      omega
    · exact ans
  · rintro ⟨w,ow,budget,val⟩ p pr _ K
    exact spare_factor_hit ow budget val p pr.pos K

#print axioms odd_index_cutoff
#print axioms cofinite_odd_index_tests
#print axioms cofinite_cofinal_odd_indices
end Arxiv.«2211.10788».OddIndexReaders
