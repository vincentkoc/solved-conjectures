import Green33SquareOrderTranslatedMasks

/-! A four-element cyclic quotient already forces the total mass
to be a square, even when the exceptional point has no specified centre. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical
private theorem four_test (a b c d k L:ℤ) (positive:0<k) (mass:a+b+c+d=k) (v:ZMod 4)
    (h0:a^2+c^2+2*b*d+a+c=L+(if v=0 then k else 0))
    (h1:2*a*b+2*c*d=L+(if v=1 then k else 0))
    (h2:b^2+d^2+2*a*c+b+d=L+(if v=2 then k else 0))
    (h3:2*a*d+2*b*c=L+(if v=3 then k else 0)):∃ u:ℤ,u^2=k:=by
  have cases:∀ z:ZMod 4,z=0 ∨ z=1 ∨ z=2 ∨ z=3:=by decide
  rcases cases v with h|h|h|h <;> subst v <;> simp (disch := decide) only [if_pos,if_neg,add_zero] at h0 h1 h2 h3
  · have zero:(a-b+c-d)^2=0:=by linear_combination h0-h1+h2-h3-mass
    have bal:a-b+c-d=0:=sq_eq_zero_iff.mp zero
    have prod:(a-c)*(b-d)=0:=by linarith only [h1,h3]
    rcases mul_eq_zero.mp prod with e|e
    · nlinarith only [h0,h2,bal,sq_eq_zero_iff.mpr e,sq_nonneg (b-d),positive]
    · exact ⟨a-c,by nlinarith only [h0,h2,bal,sq_eq_zero_iff.mpr e]⟩
  · nlinarith only [h0,h1,h2,h3,mass,positive,sq_nonneg (a-b+c-d)]
  · have zero:(a-b+c-d)^2=0:=by linear_combination h0-h1+h2-h3-mass
    have bal:a-b+c-d=0:=sq_eq_zero_iff.mp zero
    have prod:(a-c)*(b-d)=0:=by linarith only [h1,h3]
    rcases mul_eq_zero.mp prod with e|e
    · exact ⟨b-d,by nlinarith only [h0,h2,bal,sq_eq_zero_iff.mpr e]⟩
    · nlinarith only [h0,h2,bal,sq_eq_zero_iff.mpr e,sq_nonneg (a-c),positive]
  · nlinarith only [h0,h1,h2,h3,mass,positive,sq_nonneg (a-b+c-d)]

private theorem conv {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A B:Mask G) (z:G):
    (A*B).coeff z=∑ t:G,A.coeff t*B.coeff (-t+z):=by
  conv_lhs=>rw [←expand A,vector,sum_mul]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single_mul_apply]

private theorem sum4 (f:ZMod 4→ℤ):(∑ z,f z)=f 0+f 1+f 2+f 3:=Fin.sum_univ_four _

theorem four_quotient (A:Mask (ZMod 4)) (k L:ℤ) (positive:0<k) (v:ZMod 4)
    (mass:(∑ z:ZMod 4,A.coeff z)=k)
    (law:A^2+push (doubling _) A=(k:Mask (ZMod 4))*pt v+(L:Mask (ZMod 4))*whole _):
    ∃ u:ℤ,u^2=k:=by
  have eq (z:ZMod 4): (∑ t:ZMod 4,A.coeff t*A.coeff (-t+z))+
      (∑ t:ZMod 4,if t+t=z then A.coeff t else 0)=L+(if v=z then k else 0):=by
    have h:=congrArg (fun X:Mask (ZMod 4)=>X.coeff z) law
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff] at h
    simp only [pow_two,conv,push_coeff,sum_filter,
      doubling,AddMonoidHom.add_apply,AddMonoidHom.id_apply,whole,vector_coeff,mul_one,
      pt,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at h
    split_ifs at * <;> linarith only [h]
  simp only [sum4] at mass eq
  apply four_test (A.coeff 0) (A.coeff 1) (A.coeff 2) (A.coeff 3) k L positive mass v
  · have e:=eq 0
    simp only [show ( -(0:ZMod 4)+0)=0 by decide,show (0:ZMod 4)+0=0 by decide,show ( -(1:ZMod 4)+0)=3 by decide,show (1:ZMod 4)+1=2 by decide,show ( -(2:ZMod 4)+0)=2 by decide,show (2:ZMod 4)+2=0 by decide,show ( -(3:ZMod 4)+0)=1 by decide,show (3:ZMod 4)+3=2 by decide] at e
    simp (disch := decide) only [if_pos,if_neg,add_zero,zero_add] at e
    linarith only [e]
  · have e:=eq 1
    simp only [show ( -(0:ZMod 4)+1)=1 by decide,show (0:ZMod 4)+0=0 by decide,show ( -(1:ZMod 4)+1)=0 by decide,show (1:ZMod 4)+1=2 by decide,show ( -(2:ZMod 4)+1)=3 by decide,show (2:ZMod 4)+2=0 by decide,show ( -(3:ZMod 4)+1)=2 by decide,show (3:ZMod 4)+3=2 by decide] at e
    simp (disch := decide) only [if_pos,if_neg,add_zero,zero_add] at e
    linarith only [e]
  · have e:=eq 2
    simp only [show ( -(0:ZMod 4)+2)=2 by decide,show (0:ZMod 4)+0=0 by decide,show ( -(1:ZMod 4)+2)=1 by decide,show (1:ZMod 4)+1=2 by decide,show ( -(2:ZMod 4)+2)=0 by decide,show (2:ZMod 4)+2=0 by decide,show ( -(3:ZMod 4)+2)=3 by decide,show (3:ZMod 4)+3=2 by decide] at e
    simp (disch := decide) only [if_pos,if_neg,add_zero,zero_add] at e
    linarith only [e]
  · have e:=eq 3
    simp only [show ( -(0:ZMod 4)+3)=3 by decide,show (0:ZMod 4)+0=0 by decide,show ( -(1:ZMod 4)+3)=2 by decide,show (1:ZMod 4)+1=2 by decide,show ( -(2:ZMod 4)+3)=1 by decide,show (2:ZMod 4)+2=0 by decide,show ( -(3:ZMod 4)+3)=0 by decide,show (3:ZMod 4)+3=2 by decide] at e
    simp (disch := decide) only [if_pos,if_neg,add_zero,zero_add] at e
    linarith only [e]

#print axioms four_quotient
end
end Green33SquareOrder
