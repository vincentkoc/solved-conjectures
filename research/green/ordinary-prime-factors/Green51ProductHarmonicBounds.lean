import Green51ReciprocalProductFibres

/-! # Reciprocal mass of integer products with complete root spectra -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra
open scoped Classical BigOperators Topology
open Filter

noncomputable def eligible (r N : ℕ) := (range (N+1)).filter (Captures r)
noncomputable def failed (r N : ℕ) := (range (N+1)).filter fun k =>
  Squarefree k ∧ k.primeFactors.card = r ∧ ¬ Captures r k

theorem harmonic_lower {r X : ℕ} (large : 2 ≤ X) :
    (1-Green51PrimeTupleSpectra.failure r X)*(mass X)^r ≤ (r:ℝ)^r * harmonic (eligible r (X^r)) := by
  rw [success_sum large, harmonic, mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨_,_,ct,_,_⟩ := (mem_filter.mp hk).2
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast multiplicity_bound (X:=X) ct

theorem harmonic_upper {r X : ℕ} (rp : 0 < r) :
    harmonic (failed r X) ≤ Green51PrimeTupleSpectra.failure r X * (mass X)^r := by
  have t := raw_test (X:=X) rp (fun k => ¬ Captures r k)
  have swap (s : Fin r → ↥X.primesLE) :
      (if ¬ Captures r (key s) then (1:ℝ) else 0) =
        (if Captures r (key s) then 0 else 1) := by
    by_cases hit : Captures r (key s) <;> simp [hit]
  simp_rw [swap] at t
  exact t

theorem sparse_harmonic {r X : ℕ} (large : 2 ≤ X) :
    harmonic (failed (r+1) X) ≤
      ((r+1:ℕ):ℝ)^2*(mass (testCutoff (r+1))+2*((r+1:ℕ)+1))*(mass X)^r := by
  have h := mul_le_mul_of_nonneg_right (finite_failure (r:=r+1) (by omega) large)
    (pow_nonneg (mass_pos large).le (r+1))
  apply (harmonic_upper (r:=r+1) (by omega)).trans
  apply h.trans_eq
  rw [pow_succ (mass X) r]
  field_simp [(mass_pos large).ne'] <;> ring

theorem abundant_harmonic {r : ℕ} (rp : 0 < r) :
    ∀ᶠ X : ℕ in atTop, (mass X)^r / 2 ≤ (r:ℝ)^r * harmonic (eligible r (X^r)) := by
  have small := (reciprocal_prime_limit rp).eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [small,eventually_ge_atTop 2] with X hx large
  have p := pow_nonneg (mass_pos large).le r
  have h := harmonic_lower (r:=r) large
  nlinarith [mul_nonneg (show 0 ≤ 1/2-Green51PrimeTupleSpectra.failure r X by linarith) p]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.eligible
#print axioms Green51OrdinaryPrimeSpectra.failed
#print axioms Green51OrdinaryPrimeSpectra.harmonic_lower
#print axioms Green51OrdinaryPrimeSpectra.harmonic_upper
#print axioms Green51OrdinaryPrimeSpectra.sparse_harmonic
#print axioms Green51OrdinaryPrimeSpectra.abundant_harmonic
