import Green51GuaranteedPopularity

/-! # The guaranteed hyperplane count at an arbitrary density -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51DensityResponse

def permits (n : ℕ) (ε : ℝ) (M : ℕ) : Prop :=
  ∀ A : Finset (Cube n), 1/2-ε ≤ (A.dens:ℝ) →
    ∃ H : Submodule F (Cube n), n ≤ finrank F H+1 ∧ ∀ z∈H,M ≤ (representatives A z).card

noncomputable def value (n : ℕ) (ε : ℝ) : ℕ :=
  ((range (2^n+1)).filter (permits n ε)).max' ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),
    fun A _ => ⟨⊤,by simp [Cube],fun _ _ => Nat.zero_le _⟩⟩⟩

theorem at_value (n : ℕ) (ε : ℝ) : permits n ε (value n ε) :=
  (mem_filter.mp (max'_mem _ _)).2

theorem maximal {n M : ℕ} {ε : ℝ} (eps : 0 ≤ ε) (h : permits n ε M) : M ≤ value n ε := by
  have all : 1/2-ε ≤ ((univ : Finset (Cube n)).dens:ℝ) := by simp;linarith
  obtain ⟨H,_,good⟩ := h univ all
  have cap := (good 0 H.zero_mem).trans (card_le_card (filter_subset _ univ))
  have size : (univ : Finset (Cube n)).card=2^n := by simp [Cube]
  exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

theorem attained {n : ℕ} {ε : ℝ} (eps : 0 ≤ ε) :
    ∃ A : Finset (Cube n), 1/2-ε ≤ (A.dens:ℝ) ∧ ∀ H : Submodule F (Cube n),
      n ≤ finrank F H+1 → ∃ z∈H,(representatives A z).card ≤ value n ε := by
  classical
  have no : ¬permits n ε (value n ε+1) := by intro h;have := maximal eps h;omega
  unfold permits at no
  push_neg at no
  obtain ⟨A,dense,H⟩ := no
  exact ⟨A,dense,fun W dim => by obtain ⟨z,hz,small⟩ := H W dim;exact ⟨z,hz,by omega⟩⟩

end Green51DensityResponse

#print axioms Green51DensityResponse.permits
#print axioms Green51DensityResponse.value
#print axioms Green51DensityResponse.at_value
#print axioms Green51DensityResponse.maximal
#print axioms Green51DensityResponse.attained
