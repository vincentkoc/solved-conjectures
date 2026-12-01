import Green51CubicTypicalLeadingMap
import Green51CubicShearMixture
import Green51BinaryInjectiveMatrixRate
import Green51BinaryRankLimitBounds

/-! # explicit matrix-rate comparisons for both parities of the field degree -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51QuarticGraphs Green51PowerOrbitOptima
open Green51EvenRelationCovers Green51CubicRelationRanks Green51ConditionalPlaneRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {I K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem transfer (z : I → K) (e : ℕ) (size : 6 ≤ Fintype.card K) (x : ℝ)
    (unit : 0 ≤ x ∧ x ≤ 1)
    (eq : ∀ a∉leadingException I K,shearRate (fun i => (a i:K)) z e=x) :
    |coverProbability z e-x| ≤ 2*((Fintype.card K:ℝ)-1)*(3/5:ℝ)^Fintype.card I := by
  have er := mean_error (leadingException I K) (fun a => shearRate (fun i => (a i:K)) z e)
    x (coverProbability z e) (fun a => shear_unit _ z e) unit eq (sample_mean z e)
  exact er.trans (exceptional_fraction I size)

theorem even_profile {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (ev : Even m)
    (z : I → K) (e : ℕ) (i₀ : I) (size : 6 ≤ Fintype.card K)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    |coverProbability z e-missed m (Fintype.card I-m)| ≤
      2*((Fintype.card K:ℝ)-1)*(3/5:ℝ)^Fintype.card I :=
  transfer z e size _ (missed_unit _ _) (fun a ha => typical_even hm dim ev a z e ha i₀ full)

theorem odd_profile {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (odd : Odd m)
    (z : I → K) (e b : ℕ) (hn : Fintype.card I=2*m+b) (size : 6 ≤ Fintype.card K)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    |coverProbability z e-finiteProduct b m| ≤
      2*((Fintype.card K:ℝ)-1)*(3/5:ℝ)^Fintype.card I := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  apply transfer z e size _ (product_unit b m)
  intro a good
  let u := fun i => (a i:K)
  let V := (rightMap u 0 0).range
  let W := (I → F) ⧸ V
  letI : Fintype W := Fintype.ofFinite _
  have par : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  have inside : -parityVector K I∈V := by rw [par,neg_zero];exact V.zero_mem
  have sz : finrank F W=m+b := (quotient_dimension dim a good i₀).trans (by omega)
  have room : finrank F K ≤ finrank F W := by rw [dim,sz];omega
  calc
    _ = _ := (shear_law hm dim u z (fun i => (a i).ne_zero) e full).2 inside
    _ = iidFull (finrank F K) (finrank F W) := injective_rate room
    _ = _ := by rw [dim,sz,full_product]

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.transfer
#print axioms Green51CubicMatrixProfile.even_profile
#print axioms Green51CubicMatrixProfile.odd_profile
