import MinimalPrimeF19Periods

/-! # Fresh large prime divisors in every progression of exponents -/

namespace MinimalPrime.F19Blocks

/-- Any finite collection of primes represented by a modulus coprime to 17
misses a prime divisor at some term of each positive-step progression. -/
theorem fresh_prime {A d : ℕ} (hA : 0<A) (cop : Nat.Coprime 17 A)
    (hd : 0<d) (a : ℕ) :
    ∃ t q : ℕ, q.Prime ∧ ¬q ∣ A ∧ q ∣ term (a+d*t) := by
  let U := term a
  have hU : 0<U := by have := term_gt a; dsimp [U]; omega
  let T := (16*(U*A)).totient
  have hT : 0<T := Nat.totient_pos.mpr (by positivity)
  let t := T*(U+1)
  let n := a+d*t
  have per : term n ≡ U [MOD U*A] := by
    have h := term_period (Nat.coprime_mul_iff_right.mpr ⟨term_coprime a,cop⟩) a (d*(U+1))
    change term (a+d*(T*(U+1))) ≡ U [MOD U*A]
    rw [show d*(T*(U+1))=T*(d*(U+1)) by ring]
    exact h
  have dv : U∣term n := (per.dvd_iff (dvd_mul_right U A)).mpr (dvd_refl U)
  obtain ⟨v,hv⟩ := dv
  have nv : U<term n := by
    have tge : U+1≤t := by
      simpa [t] using Nat.mul_le_mul_right (U+1) (show 1≤T from hT)
    have nge : t≤n := by
      have := Nat.mul_le_mul_right t (show 1≤d from hd)
      dsimp [n]; omega
    have := term_gt n
    omega
  have vgt : 1<v := by
    by_contra! vle
    have := Nat.mul_le_mul_left U vle
    rw [←hv,mul_one] at this
    exact nv.not_ge this
  have vcon : v ≡ 1 [MOD A] := by
    apply Nat.ModEq.mul_left_cancel' hU.ne'
    simpa only [mul_one,←hv] using per
  let q := v.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qv : q ∣ v := Nat.minFac_dvd v
  refine ⟨t,q,hq,fun qa => hq.not_dvd_one ((vcon.dvd_iff qa).mp qv),?_⟩
  change q∣term n
  rw [hv]
  exact dvd_mul_of_dvd_right qv U

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.fresh_prime
