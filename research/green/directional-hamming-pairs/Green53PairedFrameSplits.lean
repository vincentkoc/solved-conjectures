import Green53WalshFrameProjections

/-! # Matched and flipped row coefficients in a fixed direction -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {I J:Type*} [Fintype I] [Fintype J]

def orientation (k:Bool) : ℝ := if k then 1 else -1

noncomputable def splitWeight (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J) (k:I×Bool) (r:V J) : ℝ :=
  if decide (form r y≠0)=k.2 then orientation k.2 * oneWeight (b k.1) (c k.1) r else 0

theorem orientation_sq (k:Bool) : orientation k * orientation k=1 := by
  cases k <;> norm_num [orientation]

theorem split_bound (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J) (k:I×Bool) (r:V J) :
    |splitWeight b c y k r|≤1 := by
  unfold splitWeight
  split_ifs
  · rw [abs_mul,show |orientation k.2|=1 by cases k.2 <;> norm_num [orientation],one_mul]
    exact oneWeight_bound _ _ _
  · norm_num

theorem basis_weight [DecidableEq I] (b:I→V J≃ₗ[F]V J) (c:I→V J)
    (ind:Function.Injective (fun e:I×J=>row (b e.1) e.2)) (i k:I) (j:J) :
    oneWeight (b i) (c i) (row (b k) j) = if i=k then spin (c i j) else 0 := by
  classical
  by_cases h:i=k
  · subst k
    have eq' (z:J) : row (b i) z=row (b i) j ↔ z=j := (row_injective _).eq_iff
    simp [oneWeight,eq',sum_filter]
  · have ne (z:J) : row (b i) z≠row (b k) j := by
      intro eq'
      exact h (congrArg Prod.fst (ind (a₁:=(i,z)) (a₂:=(k,j)) eq'))
    simp [oneWeight,ne,h]

theorem split_at [DecidableEq I] (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J)
    (ind:Function.Injective (fun e:I×J=>row (b e.1) e.2)) (p:I×Bool) (i:I) (j:J) :
    splitWeight b c y p (row (b i) j) =
      if i=p.1 ∧ decide (b i y j≠0)=p.2 then orientation p.2 * spin (c p.1 j) else 0 := by
  classical
  rw [splitWeight,row_eval,basis_weight b c ind]
  by_cases h:i=p.1 <;> by_cases h':decide (b i y j≠0)=p.2 <;> simp [h,h',Ne.symm,eq_comm]
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.orientation
#print axioms Green53DirectionalPairs.splitWeight
#print axioms Green53DirectionalPairs.orientation_sq
#print axioms Green53DirectionalPairs.split_bound
#print axioms Green53DirectionalPairs.basis_weight
#print axioms Green53DirectionalPairs.split_at
