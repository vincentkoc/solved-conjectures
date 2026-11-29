import Green33FifthMaskTransport
import Green33FifthElimination
import Green33OppositeSurplusPair

/-! At size two modulo five the central term cancels from the two
group-ring equations. Only the translates at the opposite surplus pair remain. -/
namespace Green33FifthDeficit
open Finset Green33SparseReflection Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem mask_equation (D:Finset G) (s:G) (inj:Function.Injective (fun x:G=>x+x))
    (phase:(D.card:ZMod 5)=2)
    (profile:∀ z,reps D z+diagonalReps D z=
        (if z=0 then D.card else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (mask 5 D)^2=2*(mask 5 (univ:Finset G))-mask 5 (doubled D)+2*point s+2*point (-s) := by
  ext z
  have h:=congrArg (fun n:ℕ=>(n:ZMod 5)) (profile z)
  change ((reps D z+diagonalReps D z:ℕ):ZMod 5)=_ at h
  push_cast at h
  have pt (a:G):(point a).coeff z=if z=a then 1 else 0:=by
    simp only [point,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases ha : a = z
    · subst z
      simp
    · simp [ha, Ne.symm ha]
  simp only [pow_two,mask_product,two_mul,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,pt,double_coeff D inj,mask_coeff,mem_univ,if_true]
  change (reps D z:ZMod 5)=_
  simp only [phase,ite_self] at h
  have tw (p:Prop) [Decidable p] : (if p then (2:ZMod 5) else 0) =
      (if p then 1 else 0)+(if p then 1 else 0):=by split_ifs <;> decide
  simp only [tw] at h
  linear_combination h

/-- Exact fourth-dilation identity in the group algebra of characteristic five. -/
theorem fourth_mask (D:Finset G) (s:G) (bij:Function.Bijective (fun x:G=>x+x))
    (phase:(D.card:ZMod 5)=2) (order:(Fintype.card G:ZMod 5)=1)
    (profile:∀ z,reps D z+diagonalReps D z=
        (if z=0 then D.card else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    let X:=mask 5 D
    let N:=mask 5 (doubled D)
    let P:=mask 5 (doubled (doubled D))
    let J:=mask 5 (univ:Finset G)
    X*P=3*J+(X*N)*point s+(X*N)*point (-s)+X*(point s)^2+X*(point (-s))^2+3*X-X^5 := by
  let _ : CharP (Algebra5 G) 5:=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have first:=mask_equation D s bij.1 phase profile
  have second:=congrArg (doubleMove (G:=G)) first
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,move_full bij.2 bij.1,move_mask _ bij.1,
    move_point] at second
  rw [←point_sq s,←point_sq (-s)] at second
  have kc: (D.card:Algebra5 G)=2:=by simpa only [map_natCast,map_ofNat] using congrArg (algebraMap (ZMod 5) (Algebra5 G)) phase
  have qc: (Fintype.card G:Algebra5 G)=1:=by simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 5) (Algebra5 G)) order
  have dc:(doubled D).card=D.card:=card_image_of_injective _ bij.1
  apply fifth_elimination _ _ _ _ _ _ first second
  · rw [pow_two,full_mask,card_univ,qc,one_mul]
  · rw [full_mask,dc,kc]
  · exact full_point _
  · exact full_point _
  · rw [full_mask,kc]
  · exact opposite_points _

#print axioms mask_equation
#print axioms fourth_mask
end Green33FifthDeficit
