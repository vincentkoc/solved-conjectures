import Erdos478TernarySlopeProducts
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Derivative factors and root-product reciprocity at an auxiliary prime. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

def auxiliaryCore (R : Type*) [Field R] (q : ℕ) : R[X] := X^q-X

theorem auxiliary_core_derivative {R : Type*} [Field R] {q : ℕ} [CharP R q] :
    derivative (auxiliaryCore R q) = -1 := by
  rw [auxiliaryCore,derivative_sub,derivative_X_pow,derivative_X,C_eq_natCast,
    CharP.cast_eq_zero R[X] q,zero_mul,zero_sub]

theorem auxiliary_first_slopes {R : Type*} [Field R] {q : ℕ} [hp : Fact q.Prime] [CharP R q]
    (m : ℕ) : derivative (X*(auxiliaryCore R q)^(m+1)-1) =
      (auxiliaryCore R q)^m*X*(X^(q-1)-((m:R[X])+2)) := by
  rw [derivative_sub,derivative_one,sub_zero,derivative_mul,derivative_X,one_mul,
    derivative_pow_succ,auxiliary_core_derivative,C_add,C_eq_natCast,C_1,pow_succ]
  unfold auxiliaryCore
  have qpow : (X:R[X])^q=X^(q-1)*X := by
    rw [←pow_succ,Nat.sub_add_cancel hp.out.pos]
  rw [qpow]
  ring

theorem monic_root_products_swap {R : Type*} [Field R] {f g : R[X]}
    (sf : f.Splits) (mf : f.Monic) (sg : g.Splits) (mg : g.Monic) :
    (f.roots.map g.eval).prod =
      (-1)^(f.natDegree*g.natDegree)*(g.roots.map f.eval).prod := by
  simpa only [resultant_eq_prod_eval _ _ _ le_rfl sf,resultant_eq_prod_eval _ _ _ le_rfl sg,
    mf.leadingCoeff,mg.leadingCoeff,one_pow,one_mul] using
    resultant_comm f g f.natDegree g.natDegree

theorem auxiliary_core_root_product {R : Type*} [Field R] {q m : ℕ} [hp : Fact q.Prime]
    {f : R[X]} (sf : f.Splits) (mf : f.Monic) (odd : Odd f.natDegree)
    (sg : (auxiliaryCore R q).Splits)
    (form : f=X*(auxiliaryCore R q)^(m+1)-1) :
    (f.roots.map (auxiliaryCore R q).eval).prod=1 := by
  let g := auxiliaryCore R q
  have dim : g.natDegree=q := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt
  have nz : g≠0 := by intro eq; rw [eq,natDegree_zero] at dim; exact hp.out.ne_zero dim.symm
  have mg : g.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have every : g.roots.map f.eval=g.roots.map (fun _ => (-1:R)) := by
    apply Multiset.map_congr rfl
    intro a ha
    have z : g.eval a=0 := (mem_roots nz).mp ha
    rw [form]
    change (X*g^(m+1)-1).eval a=_
    simp [z]
  have h := monic_root_products_swap sf mf sg mg
  change (f.roots.map g.eval).prod=_
  change (f.roots.map g.eval).prod=(-1)^(f.natDegree*g.natDegree)*(g.roots.map f.eval).prod at h
  rw [h,every,Multiset.map_const',Multiset.prod_replicate,sg.natDegree_eq_card_roots.symm,pow_mul,odd.neg_one_pow]
  rw [←mul_pow,neg_one_mul,neg_neg,one_pow]

#print axioms auxiliaryCore
#print axioms auxiliary_core_derivative
#print axioms auxiliary_first_slopes
#print axioms monic_root_products_swap
#print axioms auxiliary_core_root_product
end
end Erdos478.PrimeLengthSieve
