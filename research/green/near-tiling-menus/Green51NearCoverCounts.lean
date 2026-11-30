import Green51HolePartition

/-! # Counting fixed-size samples with few uncovered sites -/

open scoped Pointwise

open Finset Real
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

noncomputable def near_samples (A : Finset G) (b : ℕ) (δ : ℝ) :=
  (univ.powersetCard b).filter (fun B => (holes B A:ℝ)≤δ*b*A.card)

noncomputable def near_menu (D : Finset (Finset G)) (b : ℕ) (δ : ℝ) :=
  D.biUnion (fun A => near_samples A b δ)

noncomputable def near_fraction (D : Finset (Finset G)) (b : ℕ) (δ : ℝ) : ℝ :=
  ((near_menu D b δ).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem mem_near_sample {B A : Finset G} {b : ℕ} {δ : ℝ} :
    B∈near_samples A b δ ↔ B.card=b ∧ (holes B A:ℝ)≤δ*b*A.card := by simp [near_samples]

theorem finite_summand (A : Finset G) (ap : A.Nonempty) {b : ℕ}
    (order : Fintype.card G=b*A.card) (δ : ℝ) {z y : ℝ} (zp : 0<z) (yp : 0<y) (yu : y≤1) :
    ((near_samples A b δ).card:ℝ)*z^b*y^(δ*b)≤((1+z)^A.card-1+y)^b := by
  have ar : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ap
  have base := hole_partition A ap order zp yp.le
  apply le_trans _ base
  calc
    _ = ∑ _B∈near_samples A b δ,z^b*y^(δ*b) := by simp;ring
    _ ≤ ∑ B∈near_samples A b δ,z^B.card*y^((holes B A:ℝ)/A.card) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨sz,few⟩ := mem_near_sample.mp hb
      rw [sz]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge yp yu ((div_le_iff₀ ar).mpr few)) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun B _ => mem_powerset.mpr (subset_univ B)) (fun _ _ _ => by positivity)

theorem finite_family (D : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (order : Fintype.card G=b*a)
    (shape : ∀ A∈D,A.card=a) (δ : ℝ) {z y : ℝ} (zp : 0<z) (yp : 0<y) (yu : y≤1) :
    ((near_menu D b δ).card:ℝ)*z^b*y^(δ*b)≤D.card*((1+z)^a-1+y)^b := by
  have union : ((near_menu D b δ).card:ℝ)≤∑ A∈D,((near_samples A b δ).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  rw [mul_assoc]
  calc
    _ ≤ (∑ A∈D,((near_samples A b δ).card:ℝ))*(z^b*y^(δ*b)) := mul_le_mul_of_nonneg_right union (by positivity)
    _ = ∑ A∈D,((near_samples A b δ).card:ℝ)*z^b*y^(δ*b) := by simp only [sum_mul,mul_assoc]
    _ ≤ ∑ _A∈D,((1+z)^a-1+y)^b := by
      apply sum_le_sum
      intro A mem
      have sz := shape A mem
      have pos : 0<A.card := sz ▸ ap
      simpa only [sz] using finite_summand A (card_pos.mp pos) (show Fintype.card G=b*A.card by rw [sz,order]) δ zp yp yu
    _ = _ := by simp

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.near_samples
#print axioms Green51NearTilingMenus.near_menu
#print axioms Green51NearTilingMenus.near_fraction
#print axioms Green51NearTilingMenus.mem_near_sample
#print axioms Green51NearTilingMenus.finite_summand
#print axioms Green51NearTilingMenus.finite_family
