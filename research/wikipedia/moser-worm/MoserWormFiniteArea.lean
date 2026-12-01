import MoserWormDiskHull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite-dimensional upper and lower approximations to the original convex worm constant. -/

set_option pp.fullNames true

open scoped ENNReal Topology Pointwise

namespace MoserWorm.FiniteTests

open Set MeasureTheory Filter

def Models (m : ℕ) := {p : Plane × Finset Plane //
  p.2.card ≤ 9^m * (m+1) ∧ Passes m (hull p.1 p.2)}

noncomputable def finiteArea (m : ℕ) : ℝ≥0∞ :=
  ⨅ p : Models m, volume (hull p.val.1 p.val.2)

theorem finiteArea_le (m : ℕ) : finiteArea m ≤ convexWormCoverConstant := by
  apply le_sInf
  rintro _ ⟨X, hW, hConv, rfl⟩
  obtain ⟨c, hc⟩ := forced_inball hConv (hW.2 _ circle_is_worm)
  obtain ⟨V, hcard, hsub, hpass⟩ := finite_hull hConv hc (cover_passes hW m)
  let p : Models m := ⟨(c,V),hcard,hpass⟩
  exact (iInf_le (fun p : Models m => volume (hull p.val.1 p.val.2)) p).trans (measure_mono hsub)

theorem area_sandwich {m : ℕ} (hm : 0 < m) :
    finiteArea m ≤ convexWormCoverConstant ∧
    convexWormCoverConstant ≤ ENNReal.ofReal ((1+6*Real.pi/m)^2) * finiteArea m := by
  refine ⟨finiteArea_le m, ?_⟩
  let q := 1 + excess m
  have hp : 0 < q := by dsimp [q, excess]; positivity
  change _ ≤ ENNReal.ofReal (q^2) * ⨅ p : Models m, volume (hull p.val.1 p.val.2)
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hp)) ENNReal.ofReal_ne_top]
  refine le_iInf fun p => ?_
  let X := hull p.val.1 p.val.2
  have hconv : Convex ℝ X := convex_convexHull _ _
  have hW : q • X ∈ WormCovers := all_dilated hm (hull_compact _ _).isClosed.measurableSet hconv
    ⟨_, hull_inball _ _⟩ p.property.2
  calc
    convexWormCoverConstant ≤ volume (q • X) := sInf_le ⟨_, hW, hconv.smul q, rfl⟩
    _ = _ := by rw [Measure.addHaar_smul_of_nonneg volume hp.le]; simp [Plane, X]

theorem finiteArea_limit : Tendsto finiteArea atTop (𝓝 convexWormCoverConstant) := by
  let factor (m : ℕ) := ENNReal.ofReal ((1 + 6*Real.pi/(m : ℝ))^2)
  have h₀ : Tendsto (fun m : ℕ => 6*Real.pi/(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto factor atTop (𝓝 1) := by
    simpa [factor, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds (x := (1 : ℝ))).add h₀).pow 2)
  have h₂ : Tendsto (fun m => (factor m)⁻¹) atTop (𝓝 1) := by
    simpa using h₁.inv
  have h₃ : Tendsto (fun m => (factor m)⁻¹ * convexWormCoverConstant) atTop
      (𝓝 convexWormCoverConstant) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_mul_const (a := convexWormCoverConstant)
      (b := 1) (Or.inr one_ne_zero)).tendsto.comp h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ tendsto_const_nhds _ (.of_forall finiteArea_le)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := (area_sandwich (show 0 < m by omega)).2
  have hp : 0 < (1+6*Real.pi/(m : ℝ))^2 := by positivity
  change convexWormCoverConstant ≤ factor m * finiteArea m at h
  calc
    _ ≤ (factor m)⁻¹ * (factor m * finiteArea m) := by gcongr
    _ = finiteArea m := ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top

#print axioms area_sandwich
#print axioms finiteArea_limit

end MoserWorm.FiniteTests
