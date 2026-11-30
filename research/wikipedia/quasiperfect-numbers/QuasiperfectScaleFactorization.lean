import QuasiperfectDenseDivisors
import QuasiperfectOddSquare

/-! # Unitary factors at a prescribed divisor scale -/

open Nat
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

private theorem split_by_support (d m : ℕ) (hm : m ≠ 0) :
    ∃ e f : ℕ, m = e*f ∧ (∀ p : ℕ, p.Prime → p ∣ e → p ∣ d) ∧ d.Coprime f := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,by simp,fun p hp h ↦ (hp.not_dvd_one h).elim,by simp⟩
  | prime_pow p k hp _ =>
    by_cases h : p ∣ d
    · refine ⟨p^k,1,by simp,?_,by simp⟩
      intro l hl hd
      rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)]
    · exact ⟨1,p^k,by simp,fun l hl h' ↦ (hl.not_dvd_one h').elim,
        (hp.coprime_iff_not_dvd.mpr h).symm.pow_right k⟩
  | coprime a b ha hb _ ia ib =>
    obtain ⟨e,f,hef,he,hf⟩ := ia (by omega)
    obtain ⟨g,h,hgh,hg,hh⟩ := ib (by omega)
    refine ⟨e*g,f*h,by rw [hef,hgh]; ring,?_,hf.mul_right hh⟩
    intro p hp h
    exact (hp.dvd_mul.mp h).elim (he p hp) (hg p hp)

/-- A quasiperfect number factors as a square whose coprime parts satisfy a
quadratic congruence. The modulus and support are controlled by a divisor at
the prescribed scale. -/
theorem scale_factorization {n : ℕ} (hq : Quasiperfect n) (y : ℝ)
    (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∃ d e f : ℕ, n = (e*f)^2 ∧ d ∣ e^2 ∧ d ≤ y ∧
      y ≤ (2 * n.divisors.card : ℕ) * (d : ℝ) ∧ e.Coprime f ∧
      (∀ p : ℕ, p.Prime → p ∣ e → p ∣ d) ∧ σ 1 (e^2) ∣ 2*e^2*f^2+1 := by
  obtain ⟨_,m,hm⟩ := odd_square hq
  obtain ⟨d,hd,hdy,hscale⟩ := divisor_in_interval hq y hy hyn
  have hm0 : m ≠ 0 := by rintro rfl; simp [hm,Quasiperfect] at hq
  obtain ⟨e,f,hef,hs,hcop⟩ := split_by_support d m hm0
  have hn : n = (e*f)^2 := by simpa [pow_two,hef] using hm
  have hc : e.Coprime f := by
    by_contra! hc
    obtain ⟨p,hp,he,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hs p hp he,hf⟩) hcop
  rw [hn,mul_pow] at hd
  have hde : d ∣ e^2 := (hcop.pow_right 2).dvd_mul_right.mp hd
  refine ⟨d,e,f,hn,hde,hdy,hscale,hc,hs,?_⟩
  unfold Quasiperfect at hq
  rw [hn,mul_pow,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left 2).pow_right 2)] at hq
  exact ⟨σ 1 (f^2), by simpa [mul_assoc] using hq.symm⟩

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.scale_factorization
