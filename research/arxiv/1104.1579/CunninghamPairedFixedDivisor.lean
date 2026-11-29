import CunninghamPairedDivisorPrimeSeeds

/-! Explicit greatest common divisor over all prime seeds, with simultaneous
removal of all extra small factors at infinitely many primes. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

noncomputable def fixedDivisor (k : ℕ) := ∏ q∈(k+1).primesLE,q^(exponent k q)

theorem fixed_positive (k : ℕ) : 0<fixedDivisor k := prod_pos (fun _ h =>
  pow_pos (Nat.prime_of_mem_primesLE h).pos _)

theorem fixed_valuation (k : ℕ) {q : ℕ} (prime : q.Prime) :
    (fixedDivisor k).factorization q=exponent k q := by
  rw [fixedDivisor,Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (Nat.prime_of_mem_primesLE h).ne_zero)]
  have other (p : ℕ) (hp : p∈(k+1).primesLE) (ne : p≠q) :
      (p^exponent k p).factorization q=0 := by
    rw [(Nat.prime_of_mem_primesLE hp).factorization_pow]
    exact Finsupp.single_eq_of_ne ne.symm
  by_cases mem : q∈(k+1).primesLE
  · rw [sum_eq_single q (fun p h ne => other p h ne) (by simp [mem]),Nat.factorization_pow_self prime]
  · rw [sum_eq_zero (fun p h => other p h (fun eq => mem (eq ▸ h)))]
    exact (exponent_zero_large (by by_contra! le;exact mem (Nat.mem_primesLE.mpr ⟨le,prime⟩))).symm

theorem fixed_dvd (k : ℕ) {x : ℕ} (xp : 0<x) : fixedDivisor k∣prefixProduct k x := by
  apply (Nat.factorization_le_iff_dvd (fixed_positive k).ne' (prefix_pos k xp).ne').mp
  intro q
  by_cases prime : q.Prime
  · rw [fixed_valuation k prime]
    obtain ⟨_,_,_,_,low⟩ := local_minimum k prime
    exact low x xp
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- The same fixed divisor is obtained after deleting any finite initial segment of prime seeds. -/
theorem fixed_divisor_iff (k b D : ℕ) :
    (∀ p>b,p.Prime → D∣prefixProduct k p) ↔ D∣fixedDivisor k := by
  constructor
  · intro all
    have dn : D≠0 := by
      obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (b+1)
      intro eq
      exact (prefix_pos k pr.pos).ne' (zero_dvd_iff.mp (eq ▸ all p (by omega) pr))
    apply (Nat.factorization_le_iff_dvd dn (fixed_positive k).ne').mp
    intro q
    by_cases prime : q.Prime
    · have inf := prime_seed_minima k {q} (by simpa using prime)
      obtain ⟨p,⟨pp,hit⟩,gt⟩ := inf.exists_gt b
      rw [fixed_valuation k prime,←hit q (mem_singleton_self _)]
      exact (Nat.factorization_le_iff_dvd dn (prefix_pos k pp.pos).ne').mpr (all p gt pp) q
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
  · intro divides p _ pp
    exact divides.trans (fixed_dvd k pp.pos)

/-- Every valuation beyond the forced part can simultaneously be avoided at
the primes up to any prescribed bound. -/
theorem infinitely_many_rough_quotients (k B : ℕ) :
    {p : ℕ | p.Prime ∧ (prefixProduct k p/fixedDivisor k).Coprime B.factorial}.Infinite := by
  apply (prime_seed_minima k B.primesLE (fun _ h => Nat.prime_of_mem_primesLE h)).mono
  rintro p ⟨pp,hit⟩
  refine ⟨pp,?_⟩
  by_contra bad
  obtain ⟨q,prime,div,small⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have d := fixed_dvd k pp.pos
  have value := hit q (Nat.mem_primesLE.mpr ⟨prime.dvd_factorial.mp small,prime⟩)
  have pos := Nat.div_pos (Nat.le_of_dvd (prefix_pos k pp.pos) d) (fixed_positive k)
  have mult := prime.factorization_pos_of_dvd pos.ne' div
  rw [Nat.factorization_div d,Finsupp.tsub_apply,value,fixed_valuation k prime,Nat.sub_self] at mult
  omega

#print axioms fixed_valuation
#print axioms fixed_divisor_iff
#print axioms infinitely_many_rough_quotients
end CunninghamChain.PairedFixedDivisor
