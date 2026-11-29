import Green53SparseCharacterReadouts
import Green53LocalParityRows
import Green53SyndromeHammingBalance

/-! # Weights for translated Hamming readings in sparse bases -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

noncomputable def frameSupport (b : I → (J → F) ≃ₗ[F] (J → F)) (e : I × J) :=
  rowSupport (b e.1) e.2

noncomputable def frameWeight (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (r : Fin (Fintype.card (I × P))) (e : I × J) : ℤ :=
  let z := (Fintype.equivFin (I × P)).symm r
  if e.1=z.1 then Green51Hadamard.sign (c e.1 e.2)*Green51Hadamard.sign (b e.1 (p z.2) e.2) else 0

theorem frame_load (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (v : I × J → J) (D : ℕ) (many : ∀ j, (fiber v j).card ≤ D) :
    ∀ r j, ∑ e ∈ fiber v j, |frameWeight b c p r e| ≤ (D:ℤ) := by
  classical
  intro r j
  calc
    _ ≤ ∑ _e∈fiber v j,(1:ℤ) := by
      apply sum_le_sum
      intro e _
      have one (y : F) : |Green51Hadamard.sign y|=1 := by
        by_cases h:y=0 <;> simp [Green51Hadamard.sign,h]
      by_cases matchRow : e.1=((Fintype.equivFin (I×P)).symm r).1
      · simp [frameWeight,matchRow,abs_mul,one]
      · simp [frameWeight,matchRow]
    _ = ((fiber v j).card:ℤ) := by simp
    _ ≤ _ := by exact_mod_cast many j

theorem frame_score (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (x : J → F) (i : I) (u : P) :
    (reading (frameSupport b) (frameWeight b c p) x (Fintype.equivFin (I×P) (i,u)):ℝ) =
      (Fintype.card J:ℝ)-2*(hammingDist (b i (x+p u)) (c i):ℝ) := by
  classical
  let f (i' : I) (j : J) := Green51Hadamard.sign (c i' j) *
    Green51Hadamard.sign (b i' (p u) j) * Green51Hadamard.sign (b i' x j)
  have reduce : reading (frameSupport b) (frameWeight b c p) x (Fintype.equivFin (I×P) (i,u))=∑ j,f i j := by
    unfold reading frameWeight frameSupport
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,ite_mul,zero_mul,←sign_row]
    simpa [f,sum_ite_irrel]
  rw [reduce,←Green53AlignedBallPatterns.spin_distance]
  push_cast
  apply sum_congr rfl
  intro j _
  simp only [f,spin_as_int,map_add,Pi.add_apply,Green51Hadamard.sign_add,Int.cast_mul]
  ring
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.frameSupport
#print axioms Green53SparseFrameReadings.frameWeight
#print axioms Green53SparseFrameReadings.frame_load
#print axioms Green53SparseFrameReadings.frame_score
