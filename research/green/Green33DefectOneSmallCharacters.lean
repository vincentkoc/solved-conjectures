import Green33DefectOneOcticReadout

/-! Low-order cyclic quotients exclude the residual parameter values
through integral character equations. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
private theorem rows {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A:Mask G) (C L:ℤ) (law:A^2+push (doubling _) A=(C:Mask G)+(L:Mask G)*whole _)
    (z:G):(∑ t:G,A.coeff t*A.coeff (-t+z))+(∑ t:G,if t+t=z then A.coeff t else 0)=(if 0=z then C else 0)+L:=by
  have h:=congrArg (fun X:Mask G=>X.coeff z) law
  simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one,
    pow_two,coeff_conv,push_coeff,sum_filter,doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply,
    AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Int.cast_id,sum_ite_eq,mem_univ,if_true] using h

private theorem sum3 (f:ZMod 3→ℤ):(∑ z,f z)=f 0+f 1+f 2:=by
  have h:(univ:Finset (ZMod 3))={0,1,2}:=by decide
  rw [h]
  rw [sum_insert (by decide : (0:ZMod 3)∉({1,2}:Finset (ZMod 3)))]
  rw [sum_insert (by decide : (1:ZMod 3)∉({2}:Finset (ZMod 3)))]
  rw [sum_singleton]
  ring

theorem cyclic3_readout (A:Mask (ZMod 3)) (C L:ℤ) (sym:∀ z,A.coeff (-z)=A.coeff z)
    (law:A^2+push (doubling _) A=(C:Mask (ZMod 3))+(L:Mask (ZMod 3))*whole _):
    ∃ h:ℤ,h^2+h=C:=by
  let a (n:ℕ):=A.coeff (n:ZMod 3)
  have r:=rows A C L law
  simp only [sum3] at r
  have e0:=r (0:ZMod 3)
  change (a 0*a 0+a 1*a 2+a 2*a 1)+(a 0+0+0)=C+L at e0
  have e1:=r (1:ZMod 3)
  change (a 0*a 1+a 1*a 0+a 2*a 2)+(0+0+a 2)=0+L at e1
  have s2:a 2=a 1:=sym 1
  rw [s2] at e0 e1
  exact ⟨a 0-a 1,by linear_combination e0-e1⟩

private theorem sum4 (f:ZMod 4→ℤ):(∑ z,f z)=f 0+f 1+f 2+f 3:=by
  have h:(univ:Finset (ZMod 4))={0,1,2,3}:=by decide
  rw [h]
  rw [sum_insert (by decide : (0:ZMod 4)∉({1,2,3}:Finset (ZMod 4)))]
  rw [sum_insert (by decide : (1:ZMod 4)∉({2,3}:Finset (ZMod 4)))]
  rw [sum_insert (by decide : (2:ZMod 4)∉({3}:Finset (ZMod 4)))]
  rw [sum_singleton]
  ring

theorem cyclic4_readout (A:Mask (ZMod 4)) (C L k:ℤ) (sym:∀ z,A.coeff (-z)=A.coeff z)
    (mass:total A=k) (law:A^2+push (doubling _) A=(C:Mask (ZMod 4))+(L:Mask (ZMod 4))*whole _):
    ∃ u v:ℤ,u^2+k=C ∧ v^2+u=C:=by
  let a (n:ℕ):=A.coeff (n:ZMod 4)
  have r:=rows A C L law
  simp only [sum4] at r
  change (∑ z:ZMod 4,A.coeff z)=k at mass
  rw [sum4] at mass
  change a 0+a 1+a 2+a 3=k at mass
  have e0:=r (0:ZMod 4)
  change (a 0*a 0+a 1*a 3+a 2*a 2+a 3*a 1)+(a 0+0+a 2+0)=C+L at e0
  have e1:=r (1:ZMod 4)
  change (a 0*a 1+a 1*a 0+a 2*a 3+a 3*a 2)+(0+0+0+0)=0+L at e1
  have e2:=r (2:ZMod 4)
  change (a 0*a 2+a 1*a 1+a 2*a 0+a 3*a 3)+(0+a 1+0+a 3)=0+L at e2
  have s3:a 3=a 1:=sym 1
  rw [s3] at e0 e1 e2 mass
  refine ⟨a 0+a 2-2*a 1,a 0-a 2,?_,?_⟩
  · linear_combination e0+e2-2*e1-mass
  · linear_combination e0-e2

private theorem sum5 (f:ZMod 5→ℤ):(∑ z,f z)=f 0+f 1+f 2+f 3+f 4:=by
  have h:(univ:Finset (ZMod 5))={0,1,2,3,4}:=by decide
  rw [h]
  rw [sum_insert (by decide : (0:ZMod 5)∉({1,2,3,4}:Finset (ZMod 5)))]
  rw [sum_insert (by decide : (1:ZMod 5)∉({2,3,4}:Finset (ZMod 5)))]
  rw [sum_insert (by decide : (2:ZMod 5)∉({3,4}:Finset (ZMod 5)))]
  rw [sum_insert (by decide : (3:ZMod 5)∉({4}:Finset (ZMod 5)))]
  rw [sum_singleton]
  ring

theorem cyclic5_readout (A:Mask (ZMod 5)) (C L k:ℤ) (sym:∀ z,A.coeff (-z)=A.coeff z)
    (mass:total A=k) (law:A^2+push (doubling _) A=(C:Mask (ZMod 5))+(L:Mask (ZMod 5))*whole _):
    (2*k)%5≠1 → ∃ h:ℤ,h^2+h=C:=by
  let a (n:ℕ):=A.coeff (n:ZMod 5)
  have r:=rows A C L law
  simp only [sum5] at r
  change (∑ z:ZMod 5,A.coeff z)=k at mass
  rw [sum5] at mass
  change a 0+a 1+a 2+a 3+a 4=k at mass
  have e0:=r (0:ZMod 5)
  change (a 0*a 0+a 1*a 4+a 2*a 3+a 3*a 2+a 4*a 1)+(a 0+0+0+0+0)=C+L at e0
  have e1:=r (1:ZMod 5)
  change (a 0*a 1+a 1*a 0+a 2*a 4+a 3*a 3+a 4*a 2)+(0+0+0+a 3+0)=0+L at e1
  have e2:=r (2:ZMod 5)
  change (a 0*a 2+a 1*a 1+a 2*a 0+a 3*a 4+a 4*a 3)+(0+a 1+0+0+0)=0+L at e2
  have s3:a 3=a 2:=sym 2
  have s4:a 4=a 1:=sym 1
  rw [s3,s4] at e0 e1 e2 mass
  intro residue
  have d:(a 1-a 2)*(2*a 0-a 1-a 2-1)=0:=by linear_combination e1-e2
  rcases mul_eq_zero.mp d with eql|bad
  · have eq:a 1=a 2:=by omega
    rw [eq] at e0 e1
    exact ⟨a 0-a 2,by linear_combination e0-e1⟩
  · omega

#print axioms cyclic3_readout
#print axioms cyclic4_readout
#print axioms cyclic5_readout
end
end Green33FiniteDefectOne
