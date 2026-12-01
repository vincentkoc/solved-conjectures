import BinaryProfilePairings
import Mathlib.Algebra.MvPolynomial.Basic

/-! Counts for a prescribed directional profile as coefficients of the local matching polynomial. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

noncomputable def localPolynomial {A D : Type*} [Fintype A] (w : A → D →₀ ℕ) :
    MvPolynomial D ℕ := ∑ x, monomial (w x) 1

theorem monomial_product {I D : Type*} (P : Finset I) (w : I → D →₀ ℕ) :
    (∏ i ∈ P, monomial (w i) (1 : ℕ)) = monomial (∑ i ∈ P,w i) 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert i P hi ih => simp [hi,ih,monomial_mul]

theorem product_law {A D : Type*} [Fintype A] (w : A → D →₀ ℕ) (n : ℕ) :
    (localPolynomial w)^n =
      ∑ f : Fin n → A, monomial (∑ i,w (f i)) 1 := by
  classical
  calc
    _ = ∏ _i : Fin n, ∑ x : A, monomial (w x) (1:ℕ) := by simp [localPolynomial]
    _ = ∑ f : Fin n → A, ∏ i, monomial (w (f i)) (1:ℕ) := Fintype.prod_sum _
    _ = _ := sum_congr rfl (fun f _ => monomial_product univ _)

open Classical in
theorem profile_coefficient {A D : Type*} [Fintype A] (w : A → D →₀ ℕ) (n : ℕ) (u : D →₀ ℕ) :
    coeff u ((localPolynomial w)^n) =
      (univ.filter (fun f : Fin n → A => ∑ i,w (f i) = u)).card := by
  rw [product_law,coeff_sum]
  simp [coeff_monomial,eq_comm]

#print axioms Arxiv.«2607.08630».ProfileCounts.monomial_product
#print axioms Arxiv.«2607.08630».ProfileCounts.product_law
#print axioms Arxiv.«2607.08630».ProfileCounts.profile_coefficient

end Arxiv.«2607.08630».ProfileCounts
