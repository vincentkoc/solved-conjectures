import Green51OccupancyMenuCounts
import Green51NearCoverCounts

/-! # Transferring a representation histogram to a bound on uncovered sites -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes Green51TypedCoordinateMenus Green51NearTilingMenus
namespace Green51EmptyBinFrontier
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

theorem holes_are_empty (A B : Finset G) : holes B A=counts B A 0 := by
  unfold holes counts
  congr 1
  ext x
  simp [representation_zero]

theorem type_implies_near (menu : Finset (Finset G)) (b : ℕ) (μ : ℕ → ℝ) (δ : ℝ)
    (ord : ∀ A∈menu,Fintype.card G=b*A.card) (few : μ 0≤δ) :
    fraction menu b μ≤near_fraction menu b δ := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show samples menu b μ⊆near_menu menu b δ by
    intro B h
    obtain ⟨A,am,hit⟩ := mem_samples.mp h
    obtain ⟨size,stats⟩ := mem_typed.mp hit
    apply mem_biUnion.mpr
    refine ⟨A,am,mem_near_sample.mpr ⟨size,?_⟩⟩
    rw [holes_are_empty,stats 0 (by simp),ord A am,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left few (show 0≤(b:ℝ)*A.card by positivity)
    linarith only [h])

theorem near_at_most_one (menu : Finset (Finset G)) (b : ℕ) (δ : ℝ) :
    near_fraction menu b δ≤1 := by
  have cap : (near_menu menu b δ).card≤(univ : Finset G).card.choose b := by
    rw [←card_powersetCard]
    apply card_le_card
    intro B hb
    obtain ⟨A,_,h⟩ := mem_biUnion.mp hb
    exact mem_powersetCard.mpr ⟨subset_univ B,(mem_near_sample.mp h).1⟩
  rw [card_univ] at cap
  unfold near_fraction
  by_cases z : (Fintype.card G).choose b=0
  · simp [z]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero z)).mpr (by exact_mod_cast cap)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.holes_are_empty
#print axioms Green51EmptyBinFrontier.type_implies_near
#print axioms Green51EmptyBinFrontier.near_at_most_one
