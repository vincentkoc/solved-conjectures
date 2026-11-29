import Green51ThinningPopularSums

/-! # Extracting a fixed set of directions that survive erasures -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green51AffineMultiplicity
open scoped Classical Pointwise
namespace Green51SparseReliability

def survives {n : ℕ} (C D : Finset (Cube n)) (t : ℕ) : Prop :=
  ∀ B ⊆ C,(C\B).card≤t → D⊆B+B

theorem reliable_square {n : ℕ} (A D : Finset (Cube n)) (t : ℕ) {s : ℝ} (hs : 0<s)
    (rich : ∀ z∈D,s ≤ (representatives A z).card) (fits : (2*t+1:ℕ) ≤ s) :
    ∃ C ⊆ A,survives C D t ∧
      s*(((C.card-1:ℕ):ℝ))^2 ≤ 16*(2*(t:ℝ)+n+2)*(A.card:ℝ)^2 := by
  obtain ⟨C,sub,many,small⟩ := sparse_multiplicities A D (2*t+1) hs rich fits
  refine ⟨C,sub,?_,?_⟩
  · intro B inc cost z hz
    have loss := deletion_loss C B z
    have high := many z hz
    exact (one_pair B z).mp (by omega)
  · push_cast at small
    by_cases zero : C.card=0
    · simp [zero];positivity
    · have pos : 1≤C.card := by omega
      have upper : ((C.card-1:ℕ):ℝ) ≤ 2*A.card*sqrt (4*(2*(t:ℝ)+1+n+1)/s) := by
        rw [Nat.cast_sub pos,Nat.cast_one]
        linarith
      have squared := pow_le_pow_left₀ (show 0≤((C.card-1:ℕ):ℝ) by positivity) upper 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at squared
      refine (mul_le_mul_of_nonneg_left squared hs.le).trans_eq ?_
      field_simp
      ring

end Green51SparseReliability

#print axioms Green51SparseReliability.survives
#print axioms Green51SparseReliability.reliable_square
