import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Squarefree

/-! Every divisor of a decimal exponent contributes a nontrivial factor of its string of nines. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

open Finset Polynomial

def nines (n : ℕ) := 10^n-1

noncomputable def cycloPart (d : ℕ) := ((cyclotomic d ℤ).eval 10).natAbs

theorem cyclo_large {d : ℕ} (hd : 0<d) : 1 < cycloPart d := by
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with eq | large
  · subst d
    norm_num [cycloPart,cyclotomic_one]
  · have h := sub_one_lt_natAbs_cyclotomic_eval large (by decide : (10:ℕ) ≠ 1)
    exact lt_trans (by decide : 1 < 10-1) h

theorem nines_product {n : ℕ} (hn : 0<n) : (∏ d ∈ n.divisors, cycloPart d) = nines n := by
  have eq := congrArg (Polynomial.eval (10:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at eq
  have h := congrArg Int.natAbsHom eq
  rw [map_prod] at h
  have cast : (10:ℤ)^n-1 = ((nines n:ℕ):ℤ) := by
    unfold nines
    have pos : 0 < 10^n := by positivity
    simp [Nat.cast_sub (show 1 ≤ 10^n by omega)]
  simpa [cast,cycloPart] using h

theorem factor_length {I : Type} (F : Finset I) (v : I → ℕ) (h : ∀ i ∈ F, 1<v i) :
    F.card ≤ (∏ i ∈ F, v i).primeFactorsList.length := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have gt := h i (mem_insert_self ..)
    have prev (j) (hj : j ∈ F) := h j (mem_insert_of_mem hj)
    have pos : 0 < ∏ j ∈ F,v j := Finset.prod_pos (fun j hj => lt_trans Nat.zero_lt_one (prev j hj))
    rw [card_insert_of_notMem hi,prod_insert hi,(Nat.perm_primeFactorsList_mul (by omega) (by omega : (∏ j ∈ F,v j) ≠ 0)).length_eq,List.length_append]
    have non := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil (v i)).mpr gt)
    have bound := ih prev
    omega

theorem many_factors {n : ℕ} (hn : 0<n) : n.divisors.card ≤ (nines n).primeFactorsList.length := by
  rw [←nines_product hn]
  exact factor_length _ _ (fun d hd => cyclo_large (Nat.pos_of_mem_divisors hd))

theorem subset_products (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    2^P.card ≤ (∏ p ∈ P,p).divisors.card := by
  classical
  let f (S : Finset ℕ) := ∏ p ∈ S,p
  have primes {S : Finset ℕ} (hs : S ⊆ P) : (f S).primeFactors = S :=
    Nat.primeFactors_prod (fun p h => hp p (hs h))
  have inj : Set.InjOn f ↑P.powerset := by
    intro S hS U hU eq
    rw [←primes (mem_powerset.mp hS),←primes (mem_powerset.mp hU),eq]
  have sub : P.powerset.image f ⊆ (f P).divisors := by
    intro n hn
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset S P _ (mem_powerset.mp hS),
      (Finset.prod_pos fun p h => (hp p h).pos).ne'⟩
  simpa [card_image_of_injOn inj] using card_le_card sub

#print axioms SmithNumber.MultipleCounts.nines_product
#print axioms SmithNumber.MultipleCounts.many_factors
#print axioms SmithNumber.MultipleCounts.subset_products

end SmithNumber.MultipleCounts
