import CunninghamJonesQuarticResolvent
import Mathlib.Algebra.Polynomial.Splits

/-! Resolvent roots and their Vandermonde in a splitting field of the quartic. -/
namespace CunninghamChain.QuarticGalois
open Polynomial
noncomputable section
variable {E : Type*} [Field E]

structure Four (m : E) where
  a : E
  b : E
  c : E
  d : E
  sum_one : a+b+c+d= -1
  sum_two : a*b+a*c+a*d+b*c+b*d+c*d=1
  sum_three : a*b*c+a*b*d+a*c*d+b*c*d= -1
  product : a*b*c*d=m

theorem four_of_splits {m : E} (sp : (quartic m).Splits) : Nonempty (Four m) := by
  have ⟨mon,deg⟩ := quartic_shape m
  obtain ⟨a,b,c,d,list⟩ := Multiset.card_eq_four.mp (sp.natDegree_eq_card_roots.symm.trans deg)
  have h := sp.eq_prod_roots_of_monic mon
  rw [list] at h
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.map_singleton,Multiset.prod_singleton] at h
  have poly : (quartic m)=X^4-C (a+b+c+d)*X^3+C (a*b+a*c+a*d+b*c+b*d+c*d)*X^2-
      C (a*b*c+a*b*d+a*c*d+b*c*d)*X+C (a*b*c*d) := by
    rw [h]
    simp only [map_add,map_mul]
    ring
  obtain ⟨h₃,h₂,h₁,h₀⟩ := And.intro (congrArg (fun f : E[X] => f.coeff 3) poly)
    (And.intro (congrArg (fun f : E[X] => f.coeff 2) poly)
      (And.intro (congrArg (fun f : E[X] => f.coeff 1) poly) (congrArg (fun f : E[X] => f.coeff 0) poly)))
  simp only [quartic,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₃ h₂ h₁ h₀
  norm_num at h₃ h₂ h₁ h₀
  exact ⟨⟨a,b,c,d,by linear_combination h₃,by linear_combination -h₂,by linear_combination h₁,by linear_combination -h₀⟩⟩

namespace Four
variable {m : E} (F : Four m)
def u := F.a*F.b+F.c*F.d
def v := F.a*F.c+F.b*F.d
def w := F.a*F.d+F.b*F.c

theorem resolvent_sums : F.u+F.v+F.w=1 ∧
    F.u*F.v+F.u*F.w+F.v*F.w=1-4*m ∧ F.u*F.v*F.w=1-3*m := by
  refine ⟨?_,?_,?_⟩
  · dsimp [u,v,w]; linear_combination F.sum_two
  · calc
      _ = (F.a+F.b+F.c+F.d)*(F.a*F.b*F.c+F.a*F.b*F.d+F.a*F.c*F.d+F.b*F.c*F.d)-4*(F.a*F.b*F.c*F.d) := by dsimp [u,v,w]; ring
      _ = _ := by rw [F.sum_one,F.sum_three,F.product];ring
  · calc
      _ = (F.a+F.b+F.c+F.d)^2*(F.a*F.b*F.c*F.d)+(F.a*F.b*F.c+F.a*F.b*F.d+F.a*F.c*F.d+F.b*F.c*F.d)^2-
        4*(F.a*F.b+F.a*F.c+F.a*F.d+F.b*F.c+F.b*F.d+F.c*F.d)*(F.a*F.b*F.c*F.d) := by dsimp [u,v,w];ring
      _ = _ := by rw [F.sum_one,F.sum_three,F.sum_two,F.product];ring

theorem resolvent_zero : (resolvent m).eval F.u=0 := by
  obtain ⟨s,t,p⟩ := F.resolvent_sums
  simp only [resolvent,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C]
  linear_combination F.u^2*s-F.u*t+p

theorem vandermonde_square :
    ((F.u-F.v)*(F.v-F.w)*(F.w-F.u))^2=256*m^3-203*m^2+88*m-16 := by
  obtain ⟨s,t,p⟩ := F.resolvent_sums
  calc
    _ = (F.u+F.v+F.w)^2*(F.u*F.v+F.u*F.w+F.v*F.w)^2-4*(F.u*F.v+F.u*F.w+F.v*F.w)^3-
      4*(F.u+F.v+F.w)^3*(F.u*F.v*F.w)-27*(F.u*F.v*F.w)^2+
      18*(F.u+F.v+F.w)*(F.u*F.v+F.u*F.w+F.v*F.w)*(F.u*F.v*F.w) := by ring
    _ = _ := by rw [s,t,p];ring

#print axioms resolvent_zero
#print axioms vandermonde_square
end Four
end
end CunninghamChain.QuarticGalois
