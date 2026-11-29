import Green33DilatedEnergyIdentity

/-! Multiplication by a labeled point shifts coefficients. Doubling
acts on characteristic-five masks by a ring homomorphism. -/
namespace Green33FifthDeficit
open Finset Green33SparseReflection Green33ReflectionRigidity Green33DilatedProfile
open scoped Classical Pointwise
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G]

abbrev Algebra5 (G:Type) [AddCommGroup G] := AddMonoidAlgebra (ZMod 5) G

noncomputable def point (z:G):Algebra5 G:=AddMonoidAlgebra.single z 1

def doubled (D:Finset G):Finset G:=D.image (fun y=>y+y)

noncomputable def doubleMove : Algebra5 G →+* Algebra5 G :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 5)
    {toFun:=fun y:G=>y+y, map_zero':=zero_add _, map_add':=fun x y=>by abel}

omit [DecidableEq G] in
theorem shift_coeff (A:Algebra5 G) (s z:G) : (A*point s).coeff z=A.coeff (z-s):=by
  rw [point,AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (z-s) (fun _ _=>eq_sub_iff_add_eq.symm),mul_one]

omit [DecidableEq G] in
theorem point_sq (s:G):(point s)^2=point (s+s):=by
  simp [point,pow_two,AddMonoidAlgebra.single_mul_single]

omit [DecidableEq G] in
theorem opposite_points (s:G):point s*point (-s)=1:=by
  simp [point,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]

omit [DecidableEq G] in
theorem move_point (s:G):doubleMove (point s)=point (s+s):=by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single s 1)=_
  rw [AddMonoidAlgebra.mapDomain_single];rfl

theorem move_mask (D:Finset G) (inj:Function.Injective (fun y:G=>y+y)) :
    doubleMove (mask 5 D)=mask 5 (doubled D):=by
  change doubleMove (∑ y∈D,point y)=∑ b∈doubled D,point b
  rw [map_sum,doubled,sum_image inj.injOn]
  simp only [move_point]

theorem double_coeff (D:Finset G) (inj:Function.Injective (fun y:G=>y+y)) (z:G) :
    (mask 5 (doubled D)).coeff z=(diagonalReps D z:ZMod 5):=by
  rw [mask_coeff]
  have atMost:diagonalReps D z≤1:=card_le_one.mpr (fun x hx y hy=>inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have iff:z∈doubled D ↔ 0<diagonalReps D z:=by simp [doubled,diagonalReps,card_pos,Finset.Nonempty]
  by_cases h:z∈doubled D
  · have one:diagonalReps D z=1:=by have:=iff.mp h;omega
    simp [h,one]
  · have zero:diagonalReps D z=0:=by have:=mt iff.mpr h;omega
    simp [h,zero]

theorem dilated_coeff (D:Finset G) (inj:Function.Injective (fun y:G=>y+y)) (z:G) :
    (mask 5 D*mask 5 (doubled D)).coeff z=(dilated D z:ZMod 5):=by
  rw [mul_comm]
  change ((mask 5 (doubled D))*(∑ y∈D,point y)).coeff z=_
  simp only [mul_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,shift_coeff,double_coeff D inj,
    dilated,Nat.cast_sum]

variable [Fintype G]

theorem full_point (s:G):mask 5 (univ:Finset G)*point s=mask 5 univ:=by
  ext z
  simp [shift_coeff,mask_coeff]

theorem full_mask (D:Finset G):mask 5 univ*mask 5 D=(D.card:Algebra5 G)*mask 5 univ:=by
  change mask 5 univ*(∑ a∈D,point a)=_
  simp [mul_sum,full_point,nsmul_eq_mul]

theorem move_full (onto:Function.Surjective (fun y:G=>y+y)) (inj:Function.Injective (fun y:G=>y+y)) :
    doubleMove (mask 5 (univ:Finset G))=mask 5 univ:=by
  rw [move_mask _ inj]
  congr 1
  apply eq_univ_of_forall;intro z
  obtain ⟨y,e⟩:=onto z
  exact mem_image.mpr ⟨y,mem_univ y,e⟩

#print axioms shift_coeff
#print axioms point_sq
#print axioms opposite_points
#print axioms move_point
#print axioms move_mask
#print axioms double_coeff
#print axioms dilated_coeff
#print axioms full_point
#print axioms full_mask
#print axioms move_full
end Green33FifthDeficit
