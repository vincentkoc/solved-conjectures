import Green33DefectOneOcticArithmetic
import Green33DefectOneTileMass
import Green33SquareOrderFoldedMasks

/-! On order eight the symmetric character values have the forms
u, v, a+b√2 at orders two, four and eight. The integer coefficient
readout gives the three consecutive doubling relations directly. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical

private theorem sum8 (f:ZMod 8→ℤ):(∑ z,f z)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by
  have h:(univ:Finset (ZMod 8))={0,1,2,3,4,5,6,7}:=by decide
  rw [h]
  rw [sum_insert (by decide : (0:ZMod 8)∉({1,2,3,4,5,6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (1:ZMod 8)∉({2,3,4,5,6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (2:ZMod 8)∉({3,4,5,6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (3:ZMod 8)∉({4,5,6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (4:ZMod 8)∉({5,6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (5:ZMod 8)∉({6,7}:Finset (ZMod 8)))]
  rw [sum_insert (by decide : (6:ZMod 8)∉({7}:Finset (ZMod 8)))]
  rw [sum_singleton]
  ring

theorem octic_readout (A:Mask (ZMod 8)) (C L k:ℤ) (sym:∀ z,A.coeff (-z)=A.coeff z)
    (mass:total A=k) (law:A^2+push (doubling _) A=(C:Mask (ZMod 8))+(L:Mask (ZMod 8))*whole _):
    ∃ u v a b:ℤ,u^2+k=C ∧ v^2+u=C ∧ a^2+2*b^2+v=C ∧ a*b=0:=by
  let a (n:ℕ):=A.coeff (n:ZMod 8)
  have rows (z:ZMod 8):(∑ t:ZMod 8,A.coeff t*A.coeff (-t+z))+
      (∑ t:ZMod 8,if t+t=z then A.coeff t else 0)=(if 0=z then C else 0)+L:=by
    have h:=congrArg (fun X:Mask (ZMod 8)=>X.coeff z) law
    simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one,
      pow_two,coeff_conv,push_coeff,sum_filter,doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply,
      AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Int.cast_id,sum_ite_eq,mem_univ,if_true] using h
  simp only [sum8] at rows
  change (∑ z:ZMod 8,A.coeff z)=k at mass
  rw [sum8] at mass
  change a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7=k at mass
  have e0:=rows (0:ZMod 8)
  change (a 0*a 0+a 1*a 7+a 2*a 6+a 3*a 5+a 4*a 4+a 5*a 3+a 6*a 2+a 7*a 1)+(a 0+0+0+0+a 4+0+0+0)=C+L at e0
  have e1:=rows (1:ZMod 8)
  change (a 0*a 1+a 1*a 0+a 2*a 7+a 3*a 6+a 4*a 5+a 5*a 4+a 6*a 3+a 7*a 2)+(0+0+0+0+0+0+0+0)=0+L at e1
  have e2:=rows (2:ZMod 8)
  change (a 0*a 2+a 1*a 1+a 2*a 0+a 3*a 7+a 4*a 6+a 5*a 5+a 6*a 4+a 7*a 3)+(0+a 1+0+0+0+a 5+0+0)=0+L at e2
  have e3:=rows (3:ZMod 8)
  change (a 0*a 3+a 1*a 2+a 2*a 1+a 3*a 0+a 4*a 7+a 5*a 6+a 6*a 5+a 7*a 4)+(0+0+0+0+0+0+0+0)=0+L at e3
  have e4:=rows (4:ZMod 8)
  change (a 0*a 4+a 1*a 3+a 2*a 2+a 3*a 1+a 4*a 0+a 5*a 7+a 6*a 6+a 7*a 5)+(0+0+a 2+0+0+0+a 6+0)=0+L at e4
  have s5:a 5=a 3:=sym 3
  have s6:a 6=a 2:=sym 2
  have s7:a 7=a 1:=sym 1
  rw [s5,s6,s7] at e0 e1 e2 e3 e4 mass
  refine ⟨a 0+a 4+2*a 2-2*a 1-2*a 3,a 0+a 4-2*a 2,a 0-a 4,a 1-a 3,?_,?_,?_,?_⟩
  · linear_combination e0+e4+2*e2-2*e1-2*e3-mass
  · linear_combination e0+e4-2*e2
  · linear_combination e0-e4
  · have h:2*((a 0-a 4)*(a 1-a 3))=0:=by linear_combination e1-e3
    omega

#print axioms octic_readout
end
end Green33FiniteDefectOne
