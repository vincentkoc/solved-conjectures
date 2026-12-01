import ArtinLocalProductTruncation

/-! Inclusion-exclusion for the truncated primitive-root mean over primes. -/

set_option pp.fullNames true

open Finset Filter
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

def progression (X d : ℕ) : ℕ := (X.primesLE.filter (fun p => d ∣ p-1)).card

noncomputable def coefficient (T : Finset ℕ) : ℝ := ∏ q ∈ T, -(q:ℝ)⁻¹

noncomputable def finiteProduct (Q : Finset ℕ) : ℝ :=
  ∏ q ∈ Q, (1-1/((q:ℝ)*(q-1)))

theorem divisor_expansion (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime) (p : ℕ) :
    truncation Q p = ∑ T ∈ Q.powerset, if (∏ q ∈ T, q) ∣ p-1 then coefficient T else 0 := by
  classical
  let g (q : ℕ) : ℝ := if q ∣ p-1 then -(q:ℝ)⁻¹ else 0
  have changeFactor (q : ℕ) : (if q ∣ p-1 then 1-(q:ℝ)⁻¹ else 1) = 1+g q := by
    by_cases h : q ∣ p-1 <;> simp [g,h,sub_eq_add_neg]
  simp_rw [truncation,changeFactor,prod_one_add]
  apply sum_congr rfl
  intro T hT
  have sub := mem_powerset.mp hT
  split_ifs with h
  · exact prod_congr rfl (fun q hqt => if_pos ((dvd_prod_of_mem id hqt).trans h))
  · obtain ⟨q,qt,nd⟩ : ∃ q ∈ T, ¬q ∣ p-1 := by
      by_contra! all
      exact h (Finset.prod_primes_dvd (p-1) (fun q qt => (hq q (sub qt)).prime) all)
    exact prod_eq_zero qt (if_neg nd)

theorem total_truncation (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime) (X : ℕ) :
    ∑ p ∈ X.primesLE, truncation Q p =
      ∑ T ∈ Q.powerset, coefficient T * progression X (∏ q ∈ T, q) := by
  classical
  simp_rw [divisor_expansion Q hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← sum_filter]
  simp [progression,mul_comm]

theorem squarefree_totient (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    (∏ q ∈ T, q).totient = ∏ q ∈ T, q.totient := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert p T hn ih =>
    have hp := hT p (mem_insert_self ..)
    have hs q (h : q ∈ T) := hT q (mem_insert_of_mem h)
    have cop : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hs q hq)).mpr fun e => hn (e ▸ hq)
    rw [prod_insert hn,prod_insert hn,Nat.totient_mul cop,ih hs]

theorem finite_product_expansion (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime) :
    finiteProduct Q =
      ∑ T ∈ Q.powerset, coefficient T / ((∏ q ∈ T, q).totient:ℝ) := by
  classical
  let g (q : ℕ) : ℝ := -(q:ℝ)⁻¹/(q.totient:ℝ)
  have changeFactor (q : ℕ) (h : q ∈ Q) : 1-1/((q:ℝ)*(q-1)) = 1+g q := by
    simp [g,Nat.totient_prime (hq q h),Nat.cast_sub (hq q h).one_le,
      sub_eq_add_neg,div_eq_mul_inv,mul_comm]
  unfold finiteProduct
  rw [prod_congr rfl changeFactor,prod_one_add]
  apply sum_congr rfl
  intro T ht
  rw [squarefree_totient T (fun q h => hq q (mem_powerset.mp ht h)),Nat.cast_prod]
  simp only [g,coefficient,prod_div_distrib]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.divisor_expansion
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.total_truncation
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.finite_product_expansion

end ArtinPrimitiveRootsConjecture.TranslatedVariance
