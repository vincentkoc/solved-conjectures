import Green33EvenOrderWeightedMasks
import Green33EvenOrderSurplusProfile

/-! The unique noncentral surplus, if present, is fixed by negation.
Under doubling it moves to zero, while the doubled uniform mask is
retained with multiplicity. -/
namespace Green33EvenOrderDefect
open Finset Green33FifthDeficit Green33SparseReflection Green33CrossDilation
open Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem scalar_point (v:ZMod 5) (a z:G):
    (algebraMap (ZMod 5) (Algebra5 G) v*point a).coeff z=if z=a then v else 0:=by
  rw [scalar_coeff];simp only [point,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases eq:z=a <;> simp [eq,Ne.symm]

theorem one_mask (D:Finset G) (s:G) (u E:ℕ)
    (prof:∀ z,reps D z+diagonalReps D z=(if z=0 then D.card+u else 2)+(if z=s then E else 0)) :
    (mask 5 D)^2=2*mask 5 (univ:Finset G)-weight D twice+((D.card:Algebra5 G)+u-2)+(E:Algebra5 G)*point s := by
  ext z
  have h:=congrArg (fun n:ℕ=>(n:ZMod 5)) (prof z)
  push_cast at h
  have scalar:(D.card:Algebra5 G)+u-2=
      algebraMap (ZMod 5) (Algebra5 G) ((D.card:ZMod 5)+u-2)*point (0:G):=by
    rw [show point (0:G)=(1:Algebra5 G) from rfl,mul_one,map_sub,map_add,map_ofNat,map_natCast,map_natCast]
  have err:(E:Algebra5 G)=algebraMap (ZMod 5) (Algebra5 G) (E:ZMod 5):=by rw [map_natCast]
  simp only [scalar,pow_two,mask_product,two_mul,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,err,scalar_point,weight_coeff,mask_coeff,mem_univ,if_true]
  change (reps D z:ZMod 5)=1+1-(diagonalReps D z:ZMod 5)+
    (if z=0 then (D.card:ZMod 5)+u-2 else 0)+(if z=s then (E:ZMod 5) else 0)
  split_ifs at h ⊢ <;> linear_combination h

theorem one_fifth_mask (D:Finset G) (s:G) (u E:ℕ) (extra:u+E=3) (tors:s+s=0)
    (prof:∀ z,reps D z+diagonalReps D z=(if z=0 then D.card+u else 2)+(if z=s then E else 0)) :
    let X:=mask 5 D
    let N:=weight D twice
    let P:=weight D fourfold
    let J:=mask 5 (univ:Finset G)
    let J₂:=weight (univ:Finset G) twice
    let k:Algebra5 G:=D.card
    let q:Algebra5 G:=Fintype.card G
    let L:=k+u-2
    let A:=point s
    X*P=(4*q+4)*k*J+2*(X*J₂)-2*L*(X*N)-2*E*((X*N)*A)+
      (L^2+(E:Algebra5 G)^2+L+E)*X+2*L*E*(X*A)-X^5 := by
  have first:=one_mask D s u E prof
  have second:=congrArg (doubleMove (G:=G)) first
  have p0:point (0:G)=(1:Algebra5 G):=rfl
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_natCast,move_original,move_weight,
    move_point,tors,p0,mul_one] at second
  apply fifth_identity _ _ _ _ _ _ _ _ _ _ first second
  · have h:=congrArg (fun n:ℕ=>(n:Algebra5 G)) extra
    push_cast at h;linear_combination h
  · rw [pow_two,full_mask,card_univ]
  · exact full_weight _ _
  · exact full_point _
  · exact full_mask _
  · rw [point_sq,tors,p0]

#print axioms one_mask
#print axioms one_fifth_mask
end Green33EvenOrderDefect
