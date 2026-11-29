import CunninghamPairedFixedDivisor

/-! Compare the fixed divisor of the two prefixes with the part of the factorial
supported on odd primes for which two is a primitive root. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def primitiveAt (p : ℕ) : Prop := p ≠ 2 ∧ orderOf (2 : ZMod p) = p-1

def liftedAt (p : ℕ) : Prop := primitiveAt p ∧ orderOf (2 : ZMod (p^2)) ≠ p-1

def factorialExponent (k p : ℕ) : ℕ :=
  if primitiveAt p then k.factorial.factorization p else 0

def factorialPart (k : ℕ) : ℕ :=
  ∏ p ∈ (k+1).primesLE, p^(factorialExponent k p)

theorem factorialPart_pos (k : ℕ) : 0 < factorialPart k :=
  prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primesLE h).pos _

theorem factorialExponent_le (k : ℕ) {p : ℕ} (hp : p.Prime) :
    factorialExponent k p ≤ exponent k p := by
  by_cases h : primitiveAt p
  · have le := Nat.factorization_factorial_le_div_pred hp k
    simp only [factorialExponent,if_pos h,exponent,h.1,h.2,ne_eq,not_true_eq_false,
      or_self,if_false]
    split <;> omega
  · simp [factorialExponent,h]

theorem factorialPart_dvd_fixed (k : ℕ) : factorialPart k ∣ fixedDivisor k :=
  prod_dvd_prod_of_dvd _ _ fun p hp =>
    pow_dvd_pow p (factorialExponent_le k (Nat.prime_of_mem_primesLE hp))

theorem factorialPart_valuation (k : ℕ) {q : ℕ} (hq : q.Prime) :
    (factorialPart k).factorization q = factorialExponent k q := by
  rw [factorialPart,Nat.factorization_prod_apply (fun p h =>
    pow_ne_zero _ (Nat.prime_of_mem_primesLE h).ne_zero)]
  have other (p : ℕ) (hp : p∈(k+1).primesLE) (ne : p≠q) :
      (p^factorialExponent k p).factorization q=0 := by
    rw [(Nat.prime_of_mem_primesLE hp).factorization_pow]
    exact Finsupp.single_eq_of_ne ne.symm
  by_cases mem : q∈(k+1).primesLE
  · rw [sum_eq_single q (fun p h ne => other p h ne) (by simp [mem]),Nat.factorization_pow_self hq]
  · have big : k+1<q := by by_contra! le;exact mem (Nat.mem_primesLE.mpr ⟨le,hq⟩)
    rw [sum_eq_zero (fun p h => other p h (fun eq => mem (eq ▸ h)))]
    exact Nat.eq_zero_of_le_zero ((factorialExponent_le k hq).trans (exponent_zero_large big).le) |>.symm

theorem factorialPart_dvd_factorial (k : ℕ) : factorialPart k ∣ k.factorial := by
  apply (Nat.factorization_le_iff_dvd (factorialPart_pos k).ne' (Nat.factorial_ne_zero k)).mp
  intro p
  by_cases h : p.Prime
  · rw [factorialPart_valuation k h,factorialExponent]
    split <;> omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ h]

#print axioms factorialPart_dvd_fixed
#print axioms factorialPart_valuation
#print axioms factorialPart_dvd_factorial
end
end CunninghamChain.PairedFixedDivisor
