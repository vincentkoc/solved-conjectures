import HosoyaCyclotomicProgressionMean
import HosoyaOddJointRootLaw

/-! A cyclotomic root records the splitting condition in a joint Frobenius test. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Polynomial Erdos478 Erdos478.FrobeniusCounts MulAction
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

omit [Algebra ℚ K] in
theorem cyclotomic_good {z : K} (hz : IsPrimitiveRoot z n) :
    CollisionLaw.Good (cyclotomic n ℤ) ∧ ((cyclotomic n ℤ).map (Int.castRingHom K)).Splits := by
  have pos := NeZero.pos n
  refine ⟨⟨cyclotomic.monic ..,?_,?_⟩,?_⟩
  · rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr pos
  · rw [map_cyclotomic_int]
    exact separable_cyclotomic n ℚ
  · rw [map_cyclotomic_int,cyclotomic_eq_prod_X_sub_primitiveRoots hz]
    exact Splits.prod (fun x _ => Splits.X_sub_C x)

private theorem root_mem (x : K) :
    x ∈ ((cyclotomic n ℤ).map (Int.castRingHom ℚ)).rootSet K ↔ IsPrimitiveRoot x n := by
  rw [map_cyclotomic_int,(cyclotomic.monic n ℚ).mem_rootSet,←eval_map_algebraMap,
    map_cyclotomic]
  exact isRoot_cyclotomic_iff

theorem cyclotomic_fixed {z : K} (hz : IsPrimitiveRoot z n) (g : Aut K) :
    0 < fixed K (cyclotomic n ℤ) g ↔ g z=z := by
  change 0 < Nat.card (fixedBy (rootType K (cyclotomic n ℤ)) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨⟨x,hx⟩,hg⟩⟩,_⟩
    have fix : g x=x := congrArg Subtype.val (mem_fixedBy.mp hg)
    obtain ⟨j,_,eq⟩ := ((root_mem x).mp hx).eq_pow_of_pow_eq_one hz.pow_eq_one
    rw [←eq,map_pow,fix]
  · intro gz
    exact ⟨⟨⟨⟨z,(root_mem z).mpr hz⟩,mem_fixedBy.mpr (Subtype.ext gz)⟩⟩,inferInstance⟩

#print axioms cyclotomic_good
#print axioms cyclotomic_fixed
end
end Arxiv.«2211.10788».OddIndexReaders
