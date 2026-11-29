import Green33PrimePowerMaskUnits
import Green33CoreSignedError

/-! The characteristic-three congruence behind the counts of two copies
of one label and one copy of another. -/
namespace Green33DilatedProfile
open Finset Green33Multiplicity Green33SparseReflection Green33CoreSpectrum Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G]

/-- Ordered pairs with output twice the second coordinate plus the first. -/
def dilated (D:Finset G) (z:G) : ℕ := ∑ a∈D,diagonalReps D (z-a)

/-- The cube of the set mask reduces to the tripled labels in characteristic three. -/
theorem cube_residue (D:Finset G) (z:G) :
    (∑ a∈D,(reps D (z-a):ZMod 3))=∑ a∈D,if 3 • a=z then (1:ZMod 3) else 0 := by
  let M:=mask 3 D
  let _ : CharP (AddMonoidAlgebra (ZMod 3) G) 3:=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AddMonoidAlgebra (ZMod 3) G)).injective 3
  have from_pairs (a:G):((M*M)*AddMonoidAlgebra.single a 1).coeff z=(reps D (z-a):ZMod 3):=by
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (z-a) (fun _ _=>eq_sub_iff_add_eq.symm)]
    rw [mul_one]
    exact mask_product (p:=3) D D (z-a)
  have left:(M^3).coeff z=∑ a∈D,(reps D (z-a):ZMod 3):=by
    rw [pow_succ,pow_two]
    change ((M*M)*(∑ a∈D,AddMonoidAlgebra.single a (1:ZMod 3))).coeff z = _
    simp only [mul_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,from_pairs]
  rw [←left]
  dsimp only [M,mask]
  rw [sum_pow_char 3]
  simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

/-- Outside the few translations of the signed error and the central
and tripled labels, every dilated count has a prescribed residue. -/
theorem typical_residue (D:Finset G) (c z:G)
    (err:∀ a∈D,signedError D c (z-a)=0) (away:∀ a∈D,z-a≠c)
    (thin:∀ a∈D,3 • a≠z) :
    (dilated D z:ZMod 3)=2*(D.card:ZMod 3) := by
  have total:∀ a∈D,reps D (z-a)+diagonalReps D (z-a)=2:=by
    intro a ha
    have h:=err a ha
    simp only [signedError,if_neg (away a ha),sub_zero] at h
    exact_mod_cast (show (reps D (z-a):ℝ)+diagonalReps D (z-a)=2 by linarith)
  have cubes:=cube_residue D z
  rw [sum_eq_zero (fun a ha=>if_neg (thin a ha))] at cubes
  have eq:(∑ a∈D,((reps D (z-a):ZMod 3)+diagonalReps D (z-a)))=2*(D.card:ZMod 3):=by
    calc
      _=∑ _a∈D,(2:ZMod 3):=sum_congr rfl (fun a ha=>by rw [←Nat.cast_add,total a ha];rfl)
      _=_:=by simp [mul_comm]
  simpa only [sum_add_distrib,cubes,zero_add,dilated,Nat.cast_sum] using eq

#print axioms cube_residue
#print axioms typical_residue
end Green33DilatedProfile
