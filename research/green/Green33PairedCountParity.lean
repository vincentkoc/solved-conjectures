import Green33DilatedFrobenius

/-! Ordered-pair parity and reflection of the full sum-count profile. -/
namespace Green33FifthDeficit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33SparseReflection
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The off-diagonal ordered pairs occur in swapped pairs. In characteristic
two their contribution vanishes from the square of the group-algebra mask. -/
theorem paired_count_even (D : Finset G) (z : G) :
    2 ∣ reps D z + diagonalReps D z := by
  let _ : CharP (AddMonoidAlgebra (ZMod 2) G) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AddMonoidAlgebra (ZMod 2) G)).injective 2
  have eq : ((reps D z : ℕ) : ZMod 2) = diagonalReps D z := by
    change ((Green33BipartiteEnergy.mixed D D z : ℕ) : ZMod 2) = _
    rw [←mask_product (p:=2),←sq,mask,sum_pow_char 2]
    simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,two_nsmul,diagonalReps,card_filter,
      Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [eq,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem paired_count_neg (D : Finset G) (negD : ∀ y:G, -y∈D ↔ y∈D) (z : G) :
    reps D (-z) + diagonalReps D (-z) = reps D z + diagonalReps D z := by
  congr 1
  · apply card_equiv ((Equiv.neg G).prodCongr (Equiv.neg G))
    rintro ⟨a,b⟩
    simp only [Equiv.prodCongr_apply,Equiv.neg_apply,Prod.map_apply,mem_filter,mem_product,negD]
    rw [←neg_add,neg_eq_iff_eq_neg]
  · apply card_equiv (Equiv.neg G)
    intro x
    simp only [Equiv.neg_apply,mem_filter,negD]
    rw [←neg_add,neg_eq_iff_eq_neg]

#print axioms paired_count_even
#print axioms paired_count_neg
end Green33FifthDeficit
