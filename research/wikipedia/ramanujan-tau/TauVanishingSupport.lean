import TauZeroProgressions

/-! # The prime exponents in a nonzero Ramanujan coefficient -/

namespace RamanujanTau.ZeroDensity

/-- All primes in the specified set occur with even exponent. -/
def EvenAt (P : Set ℕ) (n : ℕ) : Prop := ∀ p ∈ P, Even (n.factorization p)

def zeroPrimes : Set ℕ := {p | p.Prime ∧ τ p = 0}

lemma evenAt_mul {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {a b : ℕ} (hab : a.Coprime b) :
    EvenAt P (a*b) ↔ EvenAt P a ∧ EvenAt P b := by
  have h (p) (hp : p ∈ P) : Even ((a*b).factorization p) ↔
      Even (a.factorization p) ∧ Even (b.factorization p) := by
    rw [Nat.factorization_mul_apply_of_coprime hab]
    by_cases ha : p ∣ a
    · have hb : ¬ p ∣ b := fun hb => (hP p hp).not_dvd_one (hab ▸ Nat.dvd_gcd ha hb)
      simp [Nat.factorization_eq_zero_of_not_dvd hb]
    · simp [Nat.factorization_eq_zero_of_not_dvd ha]
  exact ⟨fun H => ⟨fun p hp => ((h p hp).mp (H p hp)).1,
                    fun p hp => ((h p hp).mp (H p hp)).2⟩,
    fun ⟨A,B⟩ p hp => (h p hp).mpr ⟨A p hp,B p hp⟩⟩

lemma evenAt_prime_pow {P : Set ℕ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    EvenAt P (p^k) ↔ (p ∈ P → Even k) := by
  constructor
  · intro h hmem
    simpa [hp.factorization_pow] using h p hmem
  · intro h q hq
    by_cases eq : p = q
    · subst q
      simpa [hp.factorization_pow] using h hq
    · simp [hp.factorization_pow,Finsupp.single_eq_of_ne (Ne.symm eq)]

/-- A zero at a prime forces alternating zero and explicit nonzero coefficients on its powers. -/
theorem zero_prime_coefficients {p : ℕ} (hz : τ p = 0)
    (hrec : ∀ k, τ (p^(k+2)) = τ p * τ (p^(k+1)) - (p:ℤ)^11 * τ (p^k)) (k : ℕ) :
    τ (p^(2*k)) = (-(p:ℤ)^11)^k ∧ τ (p^(2*k+1)) = 0 := by
  induction k with
  | zero => simp [τ_one,hz]
  | succ k ih =>
    constructor
    · rw [show 2*(k+1) = 2*k+2 by omega,hrec,hz,zero_mul,zero_sub,ih.1,pow_succ]
      ring
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,hrec,hz,zero_mul,ih.2,mul_zero,sub_zero]

/-- The classical prime-power tests and coprime multiplicativity determine the nonzero support. -/
theorem support_iff (hmul : ∀ a b : ℕ, a.Coprime b → τ (a*b) = τ a * τ b)
    (hnz : ∀ p : ℕ, p.Prime → τ p ≠ 0 → ∀ k : ℕ, τ (p^k) ≠ 0)
    (hrec : ∀ p : ℕ, p.Prime → τ p = 0 → ∀ k, τ (p^(k+2)) =
      τ p * τ (p^(k+1)) - (p:ℤ)^11 * τ (p^k))
    (n : ℕ) (hn : 0 < n) : τ n ≠ 0 ↔ EvenAt zeroPrimes n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [EvenAt,τ_one]
  | coprime a b ha hb hc ia ib =>
    rw [hmul a b hc,mul_ne_zero_iff,ia (by omega),ib (by omega),evenAt_mul (fun p hp => hp.1) hc]
  | prime_pow p k hp hk =>
    rw [evenAt_prime_pow hp]
    by_cases hz : τ p = 0
    · have hm : p ∈ zeroPrimes := ⟨hp,hz⟩
      rw [imp_iff_right hm]
      rcases Nat.even_or_odd k with ⟨a,ha⟩ | ⟨a,ha⟩
      · have he : k = 2*a := by omega
        rw [he,(zero_prime_coefficients hz (hrec p hp hz) a).1]
        exact iff_of_true (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))))
          (even_two_mul a)
      · have he : k = 2*a+1 := by omega
        rw [he,(zero_prime_coefficients hz (hrec p hp hz) a).2]
        simp
    · exact iff_of_true (hnz p hp hz k) (fun h => (hz h.2).elim)

#print axioms RamanujanTau.ZeroDensity.evenAt_mul
#print axioms RamanujanTau.ZeroDensity.evenAt_prime_pow
#print axioms RamanujanTau.ZeroDensity.zero_prime_coefficients
#print axioms RamanujanTau.ZeroDensity.support_iff
end RamanujanTau.ZeroDensity
