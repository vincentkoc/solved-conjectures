import Mathlib

/-! Simultaneous odd return exponents on unrestricted products of prime powers
whose odd prime divisors lie in the class three modulo four. -/
namespace CunninghamChain.CyclicJones

theorem extend_return {x m d n : ℕ} (h : x^d ≡ 1 [MOD m]) (dv : d∣n) : x^n ≡ 1 [MOD m] := by
  obtain ⟨l,rfl⟩ := dv
  simpa [pow_mul] using h.pow l

theorem odd_square_return (m : ℕ) (mp : 0 < m) (classify : ∀ p : ℕ,p.Prime → p∣m → p%4=3)
    (x : ℕ) (unit : x.Coprime m) : ∃ D : ℕ, Odd D ∧ x^(2*D) ≡ 1 [MOD m] := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing x with
  | zero => omega
  | one => exact ⟨1,by decide,by simp [Nat.ModEq,Nat.mod_one]⟩
  | prime_pow p n pr np =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
    have ph := classify p pr (dvd_pow_self p (by omega))
    have pod : Odd p := Nat.odd_iff.mpr (by omega)
    have half : Odd (p/2) := Nat.odd_iff.mpr (by omega)
    refine ⟨p^a*(p/2),pod.pow.mul half,?_⟩
    have twice : 2*(p/2)=p-1 := by omega
    have eq : 2*(p^a*(p/2))=(p^(a+1)).totient := by
      rw [Nat.totient_prime_pow_succ pr,←twice]
      ring
    rw [eq]
    exact Nat.ModEq.pow_totient unit
  | coprime a b ha hb ab ia ib =>
    obtain ⟨D,oddD,hD⟩ := ia (by omega) (fun p pr d => classify p pr (d.trans (dvd_mul_right ..))) x
      (unit.of_dvd_right (dvd_mul_right ..))
    obtain ⟨E,oddE,hE⟩ := ib (by omega) (fun p pr d => classify p pr (d.trans (dvd_mul_left ..))) x
      (unit.of_dvd_right (dvd_mul_left ..))
    refine ⟨D*E,oddD.mul oddE,(Nat.modEq_and_modEq_iff_modEq_mul ab).mp ⟨extend_return hD ?_,extend_return hE ?_⟩⟩
    · exact ⟨E,by ring⟩
    · exact ⟨D,by ring⟩

theorem two_odd_returns {m : ℕ} (mp : 0 < m) (classify : ∀ p : ℕ,p.Prime → p∣m → p%4=3)
    (u : Nat.Coprime 11 m) (v : Nat.Coprime 31 m) :
    ∃ D : ℕ, Odd D ∧ 11^(2*D) ≡ 1 [MOD m] ∧ 31^(2*D) ≡ 1 [MOD m] := by
  obtain ⟨a,oa,ra⟩ := odd_square_return m mp classify 11 u
  obtain ⟨b,ob,rb⟩ := odd_square_return m mp classify 31 v
  exact ⟨a*b,oa.mul ob,extend_return ra ⟨b,by ring⟩,extend_return rb ⟨a,by ring⟩⟩

#print axioms odd_square_return
#print axioms two_odd_returns
end CunninghamChain.CyclicJones
