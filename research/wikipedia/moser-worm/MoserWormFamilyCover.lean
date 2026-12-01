import MoserWormNearTests
import MoserWormCoverDilation

/-! Rigid placement of the finite point tests controls all canonical worms. -/

set_option pp.fullNames true

open scoped Pointwise

namespace MoserWorm.FiniteTests

open Metric Set MeasureTheory

def Passes (m : ℕ) (X : Set Plane) : Prop := ∀ A ∈ tests m, Fits (A : Set Plane) X

theorem cover_passes {X : Set Plane} (hX : X ∈ WormCovers) (m : ℕ) : Passes m X := by
  intro A hA
  obtain ⟨_, W, hW, hsub⟩ := test_size_and_worm m A hA
  obtain ⟨e, v, he, hw⟩ := hX.2 W hW
  exact ⟨e, v, he, hsub.trans hw⟩

theorem all_near {m : ℕ} (hm : 0 < m) {X : Set Plane} (hX : Passes m X) :
    ∀ w ∈ Worms, NearFits (3 / (m : ℝ)) w X := by
  rintro _ ⟨f, hf, rfl⟩
  let g : Trace := ⟨fun t => f t - f 0, LipschitzWith.of_dist_le_mul (fun t u => by
    simpa only [dist_sub_right] using hf.dist_le_mul t u), sub_self _⟩
  obtain ⟨A, hA, hnear⟩ := near_test hm g
  obtain ⟨e, v, he, hfits⟩ := hX A hA
  refine ⟨e, v + f 0, he, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, hz, hd⟩ := hnear t
  obtain ⟨y, hy, rfl⟩ := hfits hz
  refine ⟨y, hy, ?_⟩
  change dist (f t - f 0) (e y + v) ≤ _ at hd
  calc
    dist (f t) (e y + (v + f 0)) = dist (f t - f 0) (e y + v) := by
      simp only [dist_eq_norm]
      congr 1
      abel
    _ ≤ _ := hd

theorem all_thickened {m : ℕ} (hm : 0 < m) {X : Set Plane} (hX : Passes m X) :
    cthickening (3 / (m : ℝ)) X ∈ WormCovers :=
  ⟨isClosed_cthickening.measurableSet, fun w hw => thickened_fit (all_near hm hX w hw)⟩

noncomputable def excess (m : ℕ) : ℝ := 6 * Real.pi / m

theorem all_dilated {m : ℕ} (hm : 0 < m) {X : Set Plane} (hMeas : MeasurableSet X)
    (hConv : Convex ℝ X) (hBall : ∃ c, closedBall c radius ⊆ X) (hX : Passes m X) :
    (1 + excess m) • X ∈ WormCovers := by
  have hpos : 0 < excess m := by unfold excess; positivity
  have hscale : excess m * radius = 3 / (m : ℝ) := by
    unfold excess radius
    field_simp [Real.pi_ne_zero]
    ring
  obtain ⟨c, hc⟩ := hBall
  refine ⟨hMeas.const_smul₀ _, fun w hw => dilated_fit hConv hc hpos ?_⟩
  rw [hscale]
  exact all_near hm hX w hw

#print axioms cover_passes
#print axioms all_thickened
#print axioms all_dilated

end MoserWorm.FiniteTests
