import Green51PopularDensityWindows

/-! # Linear subspaces of popular differences for unrestricted binary-cube inputs -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Filter Real Module Green50Downsets Green50Sharp Green53ParityThreshold Green51SymmetricLayers
open scoped Classical Pointwise Topology

def LinearLaw (c : ℝ) (b : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n), 1/2-c/sqrt (n:ℝ) ≤ (A.dens:ℝ) →
    ∃ H : Submodule F (Cube n), (H : Set (Cube n)) ⊆ ↑(A+A) ∧ n ≤ finrank F H + b

def LinearPopular (c : ℝ) (b : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset (Cube n)) (m : ℕ), 1/2-c/sqrt (n:ℝ) ≤ (A.dens:ℝ) →
    (m:ℝ) * cost n b * sqrt (n:ℝ) ≤ η*(2:ℝ)^n →
      ∃ H : Submodule F (Cube n), (H : Set (Cube n)) ⊆ ↑(Green51PopularLayers.frequent A m) ∧
        n ≤ finrank F H + b

theorem linear_transfer {c d : ℝ} {b : ℕ} (h : LinearLaw d b) : LinearPopular c b (d-c) := by
  filter_upwards [h,eventually_ge_atTop 1] with n h hn A m dense lim
  have np : 0 < sqrt (n:ℝ) := sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have two : (0:ℝ) < 2^n := by positivity
  obtain ⟨A',_,card,keep⟩ := delete_sample A b m
  have cast := (Nat.cast_le (α:=ℝ)).mpr card
  push_cast at cast
  have loss := (div_le_div_iff₀ two np).mpr lim
  have dens : (A.dens:ℝ) ≤ (A'.dens:ℝ) + (m:ℝ)*cost n b/2^n := by
    rw [cube_density,cube_density,← add_div,div_le_div_iff_of_pos_right two]
    exact cast
  have above : 1/2-d/sqrt (n:ℝ) ≤ (A'.dens:ℝ) := by rw [sub_div] at loss; linarith
  obtain ⟨H,sub,high⟩ := h A' above
  refine ⟨H,?_,high⟩
  apply keep H.toAffineSubspace _ sub
  rw [Submodule.toAffineSubspace_direction]
  exact high

end Green51PopularBlockers

#print axioms Green51PopularBlockers.LinearLaw
#print axioms Green51PopularBlockers.LinearPopular
#print axioms Green51PopularBlockers.linear_transfer
