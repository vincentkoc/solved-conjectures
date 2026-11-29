import Green33FifthSurplusElimination
import Green33OppositeSurplusPair

/-! Transport the exact parity-dependent surplus through the doubling
endomorphism of the mask algebra. -/
namespace Green33CrossDilation
open Finset Green33SparseReflection Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [DecidableEq G] [Fintype G] in
theorem scalar_coeff (a:ZMod 5) (M:Algebra5 G) (z:G) :
    (algebraMap (ZMod 5) (Algebra5 G) a*M).coeff z=a*M.coeff z:=by
  rw [←Algebra.smul_def,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]

omit [Fintype G] in
private theorem at_point (a z:G):(point a).coeff z=if z=a then 1 else 0:=by
  simp only [point,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases eq:z=a <;> simp [eq,Ne.symm]

theorem parity_mask (D:Finset G) (s:G) (e:ℕ) (inj:Function.Injective (fun x:G=>x+x))
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (mask 5 D)^2=2*mask 5 (univ:Finset G)-mask 5 (doubled D)+
      ((D.card:Algebra5 G)+e-2)+2*point s+2*point (-s) := by
  ext z
  have h:=congrArg (fun n:ℕ=>(n:ZMod 5)) (prof z)
  push_cast at h
  have scalar:(D.card:Algebra5 G)+e-2=
      algebraMap (ZMod 5) (Algebra5 G) ((D.card:ZMod 5)+e-2)*point (0:G):=by
    rw [show point (0:G)=(1:Algebra5 G) from rfl,mul_one,map_sub,map_add,map_ofNat,map_natCast,map_natCast]
  have tw (p:Prop) [Decidable p] : (if p then (2:ZMod 5) else 0)=
      (if p then 1 else 0)+(if p then 1 else 0):=by split_ifs <;> decide
  simp only [scalar,pow_two,mask_product,two_mul,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,scalar_coeff,at_point,double_coeff D inj,mask_coeff,mem_univ,if_true]
  change (reps D z:ZMod 5)=_
  by_cases zero:z=0
  · simp only [if_pos zero,mul_one,tw] at h ⊢
    linear_combination h
  · simp only [if_neg zero,mul_zero,add_zero,tw] at h ⊢
    linear_combination h

theorem parity_fourth_mask (D:Finset G) (s:G) (e:ℕ) (bij:Function.Bijective (fun x:G=>x+x))
    (size:D.card^2=2*Fintype.card G+2+e)
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    let X:=mask 5 D
    let N:=mask 5 (doubled D)
    let P:=mask 5 (doubled (doubled D))
    let J:=mask 5 (univ:Finset G)
    let k:Algebra5 G:=D.card
    let L:=k+e-2
    X*P=2*k*(k^2+e+3)*J+(4+3*(k+e))*(X*N)+(X*N)*point s+(X*N)*point (-s)+
      (L^2+8+L)*X+4*L*(X*point s)+4*L*(X*point (-s))+
      6*(X*(point s)^2)+6*(X*(point (-s))^2)-X^5 := by
  let _ : CharP (Algebra5 G) 5:=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have first:=parity_mask D s e bij.1 prof
  have second:=congrArg (doubleMove (G:=G)) first
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_natCast,move_full bij.2 bij.1,
    move_mask _ bij.1,move_point] at second
  rw [←point_sq s,←point_sq (-s)] at second
  apply general_fifth_elimination _ _ _ _ _ _ _ (Fintype.card G:Algebra5 G) _ first second
  · simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun n:ℕ=>(n:Algebra5 G)) size
  · rw [pow_two,full_mask,card_univ]
  · rw [full_mask,show (doubled D).card=D.card from card_image_of_injective _ bij.1]
  · exact full_point _
  · exact full_point _
  · exact full_mask D
  · exact opposite_points _

#print axioms scalar_coeff
#print axioms parity_mask
#print axioms parity_fourth_mask
end Green33CrossDilation
