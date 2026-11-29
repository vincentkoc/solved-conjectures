import Green33ExceptionalMaskOrbit
import Green33ExceptionalNormalizedMultiplier
import Green33DefectOneTileMass

/-! The dimension-eleven exact profile forces the original set to be
invariant under doubling. Compare Zhang and Ge, §3.2, Case 5. -/
namespace Green33ExceptionalOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33CrossDilation Green33SparseReflection
open Green33ReflectionRigidity Green33Multiplicity Green33SquareOrder Green33FiniteDefectOne
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem doubled_invariant (D:Finset G) (order:Fintype.card G=243) (k:D.card=22)
    (st:reflectedPart D 0=D)
    (profile:∀ z:G,reps D z+diagonalReps D z=if z=0 then 22 else 2) :
    move G (mask 487 D)=mask 487 D := by
  let red := AddMonoidAlgebra.mapRingHom G (Int.castRingHom K)
  let X := mask 487 D
  let J := mask 487 (univ:Finset G)
  have xl : red (labels D)=X := by simp [red,labels,pt,X,mask]
  have jl : red (whole G)=J := by simp [red,whole,vector,J,mask]
  have dl : red (push (doubling G) (labels D))=move G X := by
    simp only [red,labels,pt,map_sum,push_point,AddMonoidAlgebra.mapRingHom_single,map_one,
      X,mask,move,AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single]
  have ilaw : (labels D)^2+push (doubling G) (labels D)=2*whole G+20 := by
    ext z
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,labels_sq,labels_double,two_mul,
      whole,vector_coeff]
    have c : ((20:Mask G)).coeff z=if z=0 then 20 else 0 := by
      rw [show (20:Mask G)=((20:ℤ):Mask G) by norm_num,AddMonoidAlgebra.intCast_def,
        AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
      by_cases e:z=0 <;> simp [e,Ne.symm]
    rw [c,←Nat.cast_add,profile]
    split_ifs <;> norm_num
  have law : X^2+move G X=2*J+20 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,xl,jl,dl] using congrArg red ilaw
  have tot : total (labels D)=22 := (label_total D).trans (by rw [k];rfl)
  have all : total (whole G)=243 := by simp [total,whole,vector_coeff,order]
  have mass : X*J=22*J := by
    have h:=congrArg red (whole_times (labels D))
    simpa only [tot,map_mul,map_intCast,Int.cast_ofNat,map_ofNat,jl,xl,mul_comm J X] using h
  have vol : J^2=243*J := by
    have h:=congrArg red (whole_times (whole G : Mask G))
    simpa only [all,map_mul,map_intCast,Int.cast_ofNat,map_ofNat,jl,pow_two] using h
  have two := double_bijective (K:=G) (show Odd (Fintype.card G) by rw [order];decide)
  have fixed : move G J=J := by
    change (move G)^[1] (mask 487 (univ:Finset G))=_
    rw [iter_mask]
    dsimp only [J,mask]
    simp only [pow_one,two_nsmul]
    exact Fintype.sum_equiv (Equiv.ofBijective _ two) _ _ (fun _=>rfl)
  let _ : CharP (A G) 487 := charP_of_injective_algebraMap (algebraMap K (A G)).injective 487
  exact normalized_multiplier X J (move G) law mass vol fixed (mask_orbit D order st)
    (frobenius_mask D order) (frobenius_mask univ order)

#print axioms doubled_invariant
end
end Green33ExceptionalOrder
