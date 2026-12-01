import Erdos478ResultantRemainderStep
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! An ordered square root of the resultant discriminant for a split polynomial. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial Finset Matrix

private theorem pairs_above (n : ℕ) : ∑ i : Fin n, (Ioi i).card = n*(n-1)/2 := by
  calc
    _ = ∑ i : Fin n, ((Fin.revPerm i : Fin n) : ℕ) := by
      apply sum_congr rfl
      intro i _
      change (Ioi i).card = (i.rev:ℕ)
      rw [Fin.card_Ioi, Fin.val_rev]
      omega
    _ = ∑ i : Fin n, (i:ℕ) := Equiv.sum_comp Fin.revPerm _
    _ = _ := (Fin.sum_univ_eq_sum_range id n).trans (sum_range_id n)

variable {K : Type*} [Field K] {n : ℕ}

def orderedRoot (x : Fin n → K) := (vandermonde x).det

theorem root_square (x : Fin n → K) :
    (orderedRoot x)^2 = (-1)^(n*(n-1)/2)*(∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (x i-x j)) := by
  calc
    (orderedRoot x)^2 = ∏ i, ∏ j ∈ Ioi i, (x j-x i)^2 := by
      simp only [orderedRoot,det_vandermonde,prod_pow]
    _ = ∏ i, ∏ j ∈ Ioi i, (-1)*((x i-x j)*(x j-x i)) := by
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [prod_mul_distrib]
      rw [show (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1:K)) = (-1)^(n*(n-1)/2) by
        simp only [prod_const,prod_pow_eq_pow_sum,pairs_above]]
      congr 1
      rw [←prod_mul_distrib]
      simp_rw [←prod_mul_distrib]
      exact prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b ↦ x b-x a)

noncomputable def splitPoly (x : Fin n → K) := ∏ i, (X-C (x i))

theorem split_degree (x : Fin n → K) : (splitPoly x).natDegree = n := by
  rw [splitPoly,natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))]
  simp

theorem derivative_at (x : Fin n → K) (i : Fin n) :
    (splitPoly x).derivative.eval (x i) = ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (x i-x j) := by
  classical
  have eqs : (univ : Finset (Fin n)).erase i = {i}ᶜ := by ext j; simp
  rw [splitPoly,←mul_prod_erase univ (fun j ↦ X-C (x j)) (mem_univ i),
    derivative_mul,eval_add,eval_mul,eval_mul,derivative_X_sub_C,eval_one,one_mul,eval_sub,
    eval_X,eval_C,sub_self,zero_mul,add_zero,eqs]
  simp only [eval_prod,eval_sub,eval_X,eval_C]

theorem resultant_on_roots (x : Fin n → K) :
    (splitPoly x).resultant (splitPoly x).derivative n (n-1) =
      ∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (x i-x j) := by
  have hd := (splitPoly x).natDegree_derivative_le
  rw [split_degree] at hd
  have h := resultant_prod_left univ (fun i ↦ X-C (x i)) (splitPoly x).derivative (n-1) (by simp) hd
  change (splitPoly x).resultant _ (splitPoly x).natDegree (n-1) = _ at h
  rw [split_degree] at h
  simpa only [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hd,derivative_at] using h

theorem resultant_square (x : Fin n → K) :
    (-1)^(n*(n-1)/2)*(splitPoly x).resultant (splitPoly x).derivative n (n-1) = (orderedRoot x)^2 := by
  rw [resultant_on_roots,root_square]

theorem map_orderedRoot (x : Fin n → K) (g : K ≃+* K) (σ : Equiv.Perm (Fin n))
    (hg : ∀ i, g (x i) = x (σ i)) :
    g (orderedRoot x) = ((Equiv.Perm.sign σ : ℤˣ):ℤ)*orderedRoot x := by
  change g.toRingHom (vandermonde x).det = _
  rw [g.toRingHom.map_det]
  have he : g.toRingHom.mapMatrix (vandermonde x) = (vandermonde x).submatrix σ id := by
    ext i j
    simp [vandermonde_apply,hg]
  rw [he,det_permute,orderedRoot]

#print axioms resultant_square
#print axioms map_orderedRoot
end Erdos478.DiscriminantCharacters
