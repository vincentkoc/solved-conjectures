import FeitThompsonSieveDimension
import FeitThompsonPolynomialCutoff

/-! # A square-logarithmic bound for possible failures in a fixed prime row -/

open Finset Real Filter
namespace FeitThompsonPrimeConjecture.PrimeRows

theorem certificate_count {p K : ℕ} (hp : p.Prime) (hK : p≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ((uncertified p (cutoff K N) N).card:ℝ)*(log N)^2 ≤ C*N := by
  obtain ⟨M,mp,hm⟩ := sieve_dimension_two hp
  let d := 32*(K:ℝ)
  refine ⟨2+6*(d^2*M),by positivity,?_⟩
  filter_upwards [cutoff_bounds (hp.pos.trans_le hK)] with N input
  let z := cutoff K N
  obtain ⟨zbig,level,lg,compare,small⟩ := input
  have sub : (z^(4*p))^4 ≤ N := by
    exact (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by omega : 0<z) (Nat.mul_le_mul_left 4 hK)) 4).trans level
  have bound := finite_uncertified_bound hp zbig sub
  let T := mass p z
  have tp : 0<T := mass_positive hp z
  have logs : (log N)^2 ≤ d^2*M*T := by
    have sqc := pow_le_pow_left₀ (log_natCast_nonneg N) compare 2
    rw [mul_pow] at sqc
    exact sqc.trans ((mul_le_mul_of_nonneg_left (hm z lg) (sq_nonneg d)).trans_eq (by ring))
  have frac := mul_le_mul_of_nonneg_left logs (by positivity : 0≤6*(N:ℝ)/T)
  have cancel : 6*(N:ℝ)/T*(d^2*M*T)=6*(d^2*M)*N := by field_simp
  rw [cancel] at frac
  have upper := mul_le_mul_of_nonneg_right bound (sq_nonneg (log (N:ℝ)))
  change ((uncertified p z N).card:ℝ)*(log N)^2 ≤ (2+6*(d^2*M))*N
  change _ ≤ ((z:ℝ)+1+6*N/T)*(log N)^2 at upper
  change ((z:ℝ)+1)*(log N)^2 ≤ 2*N at small
  linarith only [upper,small,frac]

theorem original_exception_count {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ((exceptional p N).card:ℝ)*(log N)^2 ≤ C*N := by
  obtain ⟨C,cp,h⟩ := certificate_count hp le_rfl
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with N bound
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (exceptional_subset p (cutoff p N) N hp)))
    (sq_nonneg (log (N:ℝ)))).trans bound

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.certificate_count
#print axioms FeitThompsonPrimeConjecture.PrimeRows.original_exception_count
