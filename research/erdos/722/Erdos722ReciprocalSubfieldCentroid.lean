import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! A translated reciprocal scalar line has a nonzero first moment.
The exact denominator is the finite-field Frobenius difference. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset Polynomial
open scoped Classical
variable {L : Type*} [Field L] (F : Subfield L) [Fintype F]

theorem subfield_root_product :
    (∏ x : F,(X-C (x:L)))=X^(Fintype.card F)-X := by
  have big := Fintype.one_lt_card (α:=F)
  let f : F[X] := X^(Fintype.card F)-X
  have mon : f.Monic := monic_X_pow_sub (by simp only [degree_X];exact_mod_cast big)
  have roots := FiniteField.roots_X_pow_card_sub_X F
  have count : f.roots.card=f.natDegree := by
    rw [show f.roots=univ.val from roots,←Finset.card_def,card_univ]
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq F big).symm
  have prod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon count
  rw [show f.roots=univ.val from roots] at prod
  change ∏ x : F,(X-C x)=X^(Fintype.card F)-X at prod
  simpa only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,Polynomial.map_pow,Subfield.subtype_apply] using
    congrArg (Polynomial.map F.subtype) prod

theorem scalar_card_zero : (Fintype.card F:L)=0 := by
  simpa only [map_natCast,map_zero] using congrArg F.subtype (FiniteField.cast_card_eq_zero F)

theorem reciprocal_sum {b : L} (outside : b∉F) :
    (b^(Fintype.card F)-b)*(∑ x : F,((x:L)-b)⁻¹)=1 := by
  classical
  have eq := subfield_root_product F
  have atB := congrArg (Polynomial.eval b) eq
  simp only [eval_prod,eval_sub,eval_X,eval_C,eval_pow] at atB
  have der := congrArg (fun P : L[X] ↦ P.derivative.eval b) eq
  simp only [derivative_prod_finset,derivative_C,sub_zero,mul_one,eval_finsetSum,eval_prod,eval_sub,eval_X,eval_C,
    derivative_sub,derivative_X_pow,scalar_card_zero F,map_zero,zero_mul,derivative_X,eval_zero,eval_one] at der
  have each (x : F) : (b^Fintype.card F-b)*((x:L)-b)⁻¹= -∏ y∈univ.erase x,(b-(y:L)) := by
    have nz : (x:L)-b≠0 := sub_ne_zero.mpr fun h ↦ outside (h ▸ x.2)
    rw [←atB,←prod_erase_mul univ (fun y : F ↦ b-(y:L)) (mem_univ x)]
    field_simp
    ring
  rw [mul_sum]
  simp_rw [each]
  rw [sum_neg_distrib,der]
  norm_num

theorem scalar_sum (large : 2<Fintype.card F) : (∑ x : F,(x:L))=0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one F 1 (by omega)
  simp only [pow_one] at h
  simpa only [map_sum,map_zero,Subfield.subtype_apply] using congrArg F.subtype h

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.subfield_root_product
#print axioms Erdos722.QuadraticCircleRigidity.scalar_card_zero
#print axioms Erdos722.QuadraticCircleRigidity.reciprocal_sum
#print axioms Erdos722.QuadraticCircleRigidity.scalar_sum
