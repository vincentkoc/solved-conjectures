import Green51MultiplicitySamplingTail

/-! # A sparse sample preserving every prescribed multiplicity -/

open scoped Pointwise

open Finset Real Green35SidonRounding Green50Downsets Green51PopularLayers Green51SparseExtraction
open scoped Classical Pointwise
namespace Green51SparseReliability

theorem simultaneous_sample {n : ℕ} (A D : Finset (Cube n)) (j : ℕ) {p : ℝ}
    (hp : p∈Set.Icc 0 1) (budget : (∑ z∈D,below A p z j) ≤ 1/2) :
    ∃ B ⊆ A,(∀ z∈D,j≤(representatives B z).card) ∧ (B.card:ℝ)<2*A.card*p+1 := by
  classical
  let bad (B : Finset (Cube n)) := D.filter (fun z => (representatives B z).card < j)
  let w : ℝ := 2*A.card*p+1
  have realcard : 0≤(A.card:ℝ)*p := mul_nonneg (by positivity) hp.1
  have pos : 0<w := by dsimp [w];linarith
  have mean : expect A (fun _ => p) (fun B => ((bad B).card:ℝ))=∑ z∈D,below A p z j := by
    simpa only [bad,below,sum_boole] using expect_sum A (fun _ => p) D
      (fun z B => if (representatives B z).card < j then (1:ℝ) else 0)
  let loss (B : Finset (Cube n)) : ℝ := B.card+w*(bad B).card
  obtain ⟨B,sub,hB⟩ := small_sample A (fun _ => p) (fun _ _ => hp) loss
  have low : loss B < w := by
    change loss B ≤ expect A (fun _ => p) (fun C => (C.card:ℝ)+w*(bad C).card) at hB
    rw [expect_add,mean_cardinality,expect_const_mul,mean] at hB
    simp only [sum_const,nsmul_eq_mul] at hB
    dsimp [w] at *
    nlinarith only [hB,mul_le_mul_of_nonneg_left budget pos.le]
  have empty : (bad B).card=0 := by
    by_contra h
    have ge : (1:ℝ)≤(bad B).card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    have f := mul_le_mul_of_nonneg_left ge pos.le
    dsimp [loss] at low
    linarith only [f,low,show 0≤(B.card:ℝ) by positivity]
  refine ⟨B,sub,?_,?_⟩
  · intro z hz
    by_contra! h
    have has : z∈bad B := mem_filter.mpr ⟨hz,h⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨z,has⟩)) empty
  · simpa only [loss,empty,Nat.cast_zero,mul_zero,add_zero,w] using low

end Green51SparseReliability

#print axioms Green51SparseReliability.simultaneous_sample
