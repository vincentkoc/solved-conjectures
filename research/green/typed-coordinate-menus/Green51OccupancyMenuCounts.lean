import Green51OccupancyTypes

/-! # Fixed-size samples realizing a histogram with some menu member -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G]

noncomputable def samples (menu : Finset (Finset G)) (b : ℕ) (μ : ℕ → ℝ) :=
  menu.biUnion (fun A => typed_samples A b μ)

noncomputable def fraction (menu : Finset (Finset G)) (b : ℕ) (μ : ℕ → ℝ) :=
  ((samples menu b μ).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem mem_samples {menu : Finset (Finset G)} {B : Finset G} {b : ℕ} {μ : ℕ → ℝ} :
    B∈samples menu b μ ↔ ∃ A∈menu,B∈typed_samples A b μ := mem_biUnion

theorem fraction_bound (menu : Finset (Finset G)) (b : ℕ) (μ : ℕ → ℝ) {P : ℝ}
    (bound : ∀ A∈menu,type_fraction A b μ≤P) : fraction menu b μ≤ menu.card*P := by
  have count : (samples menu b μ).card≤∑ A∈menu,(typed_samples A b μ).card := card_biUnion_le
  calc
    _ ≤ (∑ A∈menu,((typed_samples A b μ).card:ℝ))/((Fintype.card G).choose b:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = ∑ A∈menu,type_fraction A b μ := by rw [Finset.sum_div];rfl
    _ ≤ ∑ _A∈menu,P := sum_le_sum (fun A h => bound A h)
    _ = _ := by simp

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.samples
#print axioms Green51TypedCoordinateMenus.fraction
#print axioms Green51TypedCoordinateMenus.mem_samples
#print axioms Green51TypedCoordinateMenus.fraction_bound
