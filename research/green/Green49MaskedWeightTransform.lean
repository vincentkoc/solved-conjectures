import Green49PartialCosetMaximum
import Green49BinomialModeBounds

/-! # Generating functions for the Hamming weight on a coordinate block -/

open Finset Real
open scoped Classical

namespace Green49MaskedWeightTransform

open Green49CosetInformationSets Green49BallCoordinateSections Green49BallWeightProfile
open Green49BinomialModeBounds

theorem word_sum {I : Type*} [Fintype I] (t : ℝ) :
    (∑ y : I → F, t^(weight y)) = (1+t)^Fintype.card I := by
  classical
  have cover (x : I → F) (_ : x ∈ univ) : weight x ∈ range (Fintype.card I + 1) := by
    have le : weight x ≤ Fintype.card I := (weight_card x) ▸ card_le_univ _
    exact mem_range.mpr (by omega)
  rw [partition, ← sum_fiberwise_of_maps_to cover]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _u ∈ univ.filter (fun u : I → F => weight u = j), t^j := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp [term,layer_card]

theorem transform {n : ℕ} (J : Finset (Fin n)) (z v : ℝ) :
    (∑ x : 𝔽₂ n, z^(weight x)*v^(weight ((split J x).2))) =
      (1+z)^J.card*(1+z*v)^(n-J.card) := by
  classical
  let f (p : (J → F) × (Outside J → F)) := z^weight p.1 * (z*v)^weight p.2
  have eq (x : 𝔽₂ n) : z^weight x*v^weight ((split J x).2) = f (split J x) := by
    rw [weight_split J x, pow_add]
    simp only [f,mul_pow]
    ring
  have nc : Fintype.card (Outside J) = n-J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_subtype_compl (fun i : Fin n => i ∈ J)
  simp_rw [eq]
  rw [(split J).sum_comp f, Fintype.sum_prod_type]
  dsimp only [f]
  simp_rw [←mul_sum]
  rw [←sum_mul]
  have inn := word_sum (I := J) z
  have out := word_sum (I := Outside J) (z*v)
  rw [Fintype.card_coe] at inn
  rw [nc] at out
  convert! congrArg₂ (· * ·) inn out using 3 <;> ext <;> simp

/-- A uniform pointwise test implies an upper bound for the selected words. -/
theorem selected_bound {n r : ℕ} (J : Finset (Fin n)) (S : Finset (𝔽₂ n))
    (sub : S ⊆ ball n r) {z v a : ℝ} (zp : 0<z) (z1 : z≤1) (vp : 0<v) (an : 0≤a)
    (test : ∀ x ∈ S, a ≤ v^weight ((split J x).2)) :
    (S.card:ℝ)*z^r*a ≤ (1+z)^J.card*(1+z*v)^(n-J.card) := by
  rw [←transform]
  calc
    _ = ∑ _x ∈ S, z^r*a := by simp; ring
    _ ≤ ∑ x ∈ S, z^weight x*v^weight ((split J x).2) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul (pow_le_pow_of_le_one zp.le z1 (mem_filter.mp (sub hx)).2)
        (test x hx) an (pow_nonneg zp.le _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

end Green49MaskedWeightTransform

#print axioms Green49MaskedWeightTransform.word_sum
#print axioms Green49MaskedWeightTransform.transform
#print axioms Green49MaskedWeightTransform.selected_bound
