import Green53MatchedRowsLimit
import Green53RepeatedFrameIncidence

/-! # Pair counts after deleting arbitrary points outside the median balls -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts Green53CorrelatedReadings
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I:Type*} [Fintype I] [DecidableEq I] {n:ℕ}

noncomputable def erasedStarts (S:Finset (V (Fin n))) (y:V (Fin n)) :=
  univ.filter (fun x:V (Fin n)=>x∈S ∧ x+y∈S)

theorem empty_of_missing (S:Finset (V (Fin n))) (y:V (Fin n)) (h:y∉S+S) : erasedStarts S y=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have m := (mem_filter.mp hx).2
  exact h (mem_add.mpr ⟨x,m.1,x+y,m.2,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩)

theorem erasure_count (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (c:I→V (Fin n)) (y:V (Fin n))
    (T:Finset (V (Fin n))) :
    (univ.filter (fun x:V (Fin n)=>∀ i,n/2<hammingDist (b i x) (c i) ∧
      n/2<hammingDist (b i (x+y)) (c i))).card ≤
      (erasedStarts (outside b c (n/2) \ T) y).card+2*T.card := by
  let p : Bool→V (Fin n) := fun u=>if u then y else 0
  have er := counted_erasures b c (n/2) p T
  have eq (S:Finset (V (Fin n))) :
      univ.filter (fun x:V (Fin n)=>∀ u,x+p u∈S)=erasedStarts S y := by
    ext x
    simp [erasedStarts,p,Bool.forall_bool,and_comm]
  have er' : (erasedStarts (outside b c (n/2)) y).card ≤ (erasedStarts (outside b c (n/2) \ T) y).card+2*T.card := by
    rw [←eq,←eq]
    rw [Fintype.card_bool] at er
    convert er using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  convert er' using 2
  ext x
  simp [erasedStarts,outside_mem,forall_and]

theorem erase_bound (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (c:I→V (Fin n)) (y:V (Fin n))
    (T:Finset (V (Fin n))) (miss:y∉(outside b c (n/2) \ T)+(outside b c (n/2) \ T)) :
    medianFraction b c y≤2*((T.card:ℝ)/2^n) := by
  have er := erasure_count b c y T
  rw [empty_of_missing _ _ miss,card_empty,zero_add] at er
  unfold medianFraction
  simp only [Fintype.card_fin]
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  convert er using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.erasedStarts
#print axioms Green53DirectionalPairs.empty_of_missing
#print axioms Green53DirectionalPairs.erasure_count
#print axioms Green53DirectionalPairs.erase_bound
