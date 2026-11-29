import Green53DualParityTuples
import CunninghamFiniteTransforms

/-! # Exact moments shared with independent coordinate signs -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts CunninghamChain.OrbitMoments
open scoped Classical
variable {J P : Type*} [Fintype J] [Fintype P]

noncomputable def uniformWeight (J:Type*) [Fintype J] (_:V J) : ℝ := 1/(2:ℝ)^Fintype.card J

noncomputable def reading (r:P→V J) (a:P→ℝ) (x:V J) :=
  ∑ p,a p*(Green51Hadamard.sign (form (r p) x):ℝ)

noncomputable def coordinateRow (p:P) : V P := Pi.single p 1

theorem coordinate_reading (p:P) (x:V P) : form (coordinateRow p) x=x p := by
  classical
  simp [coordinateRow,form,Pi.single_apply,ite_mul]

theorem averaged_signs {L:Type*} [Fintype L] (r:L→V J) :
    (∑ x:V J,∏ i,(Green51Hadamard.sign (form (r i) x):ℝ))/(2:ℝ)^Fintype.card J =
      if (∑ i,r i)=0 then 1 else 0 := by
  classical
  have av := averaged_character r
  unfold character at av
  split_ifs at av ⊢ <;> exact_mod_cast av

theorem moment_expansion (r:P→V J) (a:P→ℝ) (j:ℕ) :
    moment (uniformWeight J) (reading r a) j =
    ∑ v:Fin j→P,(∏ i,a (v i))*(if (∑ i,r (v i))=0 then 1 else 0) := by
  classical
  calc
    _ = ∑ x:V J, ∑ v:Fin j→P,(∏ i,a (v i))*((∏ i,(Green51Hadamard.sign (form (r (v i)) x):ℝ))/(2:ℝ)^Fintype.card J) := by
      unfold moment uniformWeight reading
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_pow,mul_sum]
      apply sum_congr rfl
      intro v _
      rw [prod_mul_distrib]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←mul_sum,←sum_div,averaged_signs]

theorem match_moment (r:P→V J) (a:P→ℝ) {j d:ℕ} (le:j≤d) (ind:ShortIndependent r d) :
    moment (uniformWeight J) (reading r a) j =
      moment (uniformWeight P) (reading coordinateRow a) j := by
  refine (moment_expansion r a j).trans (Eq.trans ?_ (moment_expansion (J:=P) (P:=P) coordinateRow a j).symm)
  apply sum_congr rfl
  intro v _
  simp only [tuple_test r v le ind,coordinateRow,coefficients]
  congr!

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.uniformWeight
#print axioms Green53DualDistancePairs.reading
#print axioms Green53DualDistancePairs.coordinateRow
#print axioms Green53DualDistancePairs.coordinate_reading
#print axioms Green53DualDistancePairs.averaged_signs
#print axioms Green53DualDistancePairs.moment_expansion
#print axioms Green53DualDistancePairs.match_moment
