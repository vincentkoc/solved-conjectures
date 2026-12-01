import MoserWormGridCode
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! The unit-length circle forces an inscribed disk in every convex candidate. -/

set_option pp.fullNames true

namespace MoserWorm.FiniteTests

open Metric Set
open scoped Real

noncomputable def radius : ℝ := (2 * Real.pi)⁻¹

theorem radius_pos : 0 < radius := by unfold radius; positivity

def Fits (w X : Set Plane) : Prop :=
  ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), e.toLinearEquiv.det = 1 ∧
    w ⊆ (fun x => e x + v) '' X

theorem circle_is_worm : sphere (0 : Plane) radius ∈ Worms := by
  let e := Complex.orthonormalBasisOneI.repr
  let f : Time → Plane := fun t => e (circleMap 0 radius (2 * Real.pi * (t : ℝ)))
  have hp := Real.two_pi_pos
  refine ⟨f, LipschitzWith.of_dist_le_mul ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro t u
    change dist (e _) (e _) ≤ _
    rw [e.dist_map]
    have h := (lipschitzWith_circleMap 0 radius).dist_le_mul (2 * Real.pi * (t : ℝ))
      (2 * Real.pi * (u : ℝ))
    simp only [Real.coe_nnabs, abs_of_pos radius_pos, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos hp] at h
    change _ ≤ (1 : ℝ) * |(t : ℝ) - (u : ℝ)|
    simpa [radius, ← mul_assoc, hp.ne'] using h
  · rintro _ ⟨t, rfl⟩
    change dist (e _) 0 = radius
    rw [← e.map_zero, e.dist_map]
    have h := Set.mem_range_self (2 * Real.pi * (t : ℝ)) (f := circleMap 0 radius)
    rw [range_circleMap, abs_of_pos radius_pos] at h
    exact h
  · intro x hx
    have h : e.symm x ∈ sphere (0 : ℂ) |radius| := by
      rw [abs_of_pos radius_pos, mem_sphere, ← e.symm.map_zero, e.symm.dist_map]
      exact hx
    rw [← image_circleMap_Ioc] at h
    obtain ⟨a, ha, he⟩ := h
    let t : Time := ⟨a / (2 * Real.pi), div_nonneg ha.1.le hp.le, (div_le_one hp).mpr ha.2⟩
    refine ⟨t, ?_⟩
    change e (circleMap 0 radius (2 * Real.pi * (a / (2 * Real.pi)))) = x
    rw [show 2 * Real.pi * (a / (2 * Real.pi)) = a by field_simp, he, e.apply_symm_apply]

theorem forced_inball {X : Set Plane} (hX : Convex ℝ X)
    (h : Fits (sphere 0 radius) X) : ∃ c, closedBall c radius ⊆ X := by
  obtain ⟨e, v, _, h⟩ := h
  let c := e.symm (-v)
  refine ⟨c, ?_⟩
  rw [← convexHull_sphere_eq_closedBall c radius_pos.le]
  apply convexHull_min _ hX
  intro z hz
  have hz' : e z + v ∈ sphere 0 radius := by
    rw [mem_sphere, dist_zero_right, ← sub_neg_eq_add, ← dist_eq_norm,
      ← e.apply_symm_apply (-v), e.dist_map]
    exact hz
  obtain ⟨y, hy, he⟩ := h hz'
  exact (e.injective (add_right_cancel he)) ▸ hy

#print axioms circle_is_worm
#print axioms forced_inball

end MoserWorm.FiniteTests
