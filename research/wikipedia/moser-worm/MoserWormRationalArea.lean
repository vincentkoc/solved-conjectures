import MoserWormFinitePlacements
import MoserWormCoverDilation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-! Reduction of Moser's convex worm constant to polygon areas of finite rational test placements. -/

set_option pp.fullNames true

open scoped ENNReal Topology Pointwise

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests Set Metric MeasureTheory Filter

def coordinate {m : ℕ} (a : Word m) (j : Fin (m+1)) (i : Fin 2) : ℚ :=
  (vertices a j i : ℚ) / ((m:ℚ) * ((m:ℚ)+4))

theorem position_coordinate {m : ℕ} (a : Word m) (j : Fin (m+1)) (i : Fin 2) :
    position a j i = (coordinate a j i : ℝ) := by
  change scale m * (vertices a j i : ℝ) = _
  simp [coordinate,scale,div_eq_inv_mul]

noncomputable def placementArea (m : ℕ) : ℝ≥0∞ :=
  ⨅ p : Configuration m, volume (polygon p)

theorem near_all {m : ℕ} (hm : 0 < m) (p : Configuration m) {w : Set Plane} (hw : w ∈ Worms) :
    NearFits (7/(m:ℝ)) w (polygon p) := by
  obtain ⟨f,hf,rfl⟩ := hw
  let g : Trace := ⟨fun t => f t-f 0,LipschitzWith.of_dist_le_mul (fun t u => by
    simpa only [dist_sub_right] using hf.dist_le_mul t u),sub_self _⟩
  obtain ⟨A,hA,near⟩ := rational_near hm g
  obtain ⟨e,v,he,hfits⟩ := word_fits p hA
  refine ⟨e,v+f 0,he,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,hz,hd⟩ := near t
  obtain ⟨y,hy,rfl⟩ := hfits hz
  refine ⟨y,hy,?_⟩
  change dist (f t-f 0) (e y+v) ≤ _ at hd
  calc
    dist (f t) (e y+(v+f 0)) = dist (f t-f 0) (e y+v) := by
      simp only [dist_eq_norm]
      congr 1
      abel
    _ ≤ _ := hd

theorem polygon_covers {m : ℕ} (hm : 0 < m) (p : Configuration m) :
    (1+14*Real.pi/(m:ℝ)) • polygon p ∈ WormCovers := by
  have hMeas : MeasurableSet (polygon p) :=
    ((allVertices p).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
  have hconv : Convex ℝ (polygon p) := convex_convexHull _ _
  obtain ⟨c,hc⟩ := passes_inball hconv (polygon_fits p none)
  have hscale : (14*Real.pi/(m:ℝ))*radius = 7/m := by
    unfold radius
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hMeas.const_smul₀ _, fun w hw => dilated_fit hconv hc (by positivity) ?_⟩
  rw [hscale]
  exact near_all hm p hw

theorem placementArea_le {m : ℕ} (hm : 0 < m) : placementArea m ≤ convexWormCoverConstant := by
  apply le_sInf
  rintro _ ⟨X,hw,hconv,rfl⟩
  obtain ⟨p,hsub⟩ := polygon_inside hm hconv hw
  exact (iInf_le (fun p : Configuration m => volume (polygon p)) p).trans (measure_mono hsub)

theorem original_sandwich {m : ℕ} (hm : 0 < m) :
    placementArea m ≤ convexWormCoverConstant ∧
      convexWormCoverConstant ≤ ENNReal.ofReal ((1+14*Real.pi/(m:ℝ))^2)*placementArea m := by
  refine ⟨placementArea_le hm,?_⟩
  let q := 1+14*Real.pi/(m:ℝ)
  have hp : 0 < q := by dsimp [q]; positivity
  change _ ≤ ENNReal.ofReal (q^2) * ⨅ p : Configuration m, volume (polygon p)
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hp)) ENNReal.ofReal_ne_top]
  refine le_iInf fun p => ?_
  have hc : Convex ℝ (polygon p) := convex_convexHull _ _
  calc
    convexWormCoverConstant ≤ volume (q • polygon p) :=
      sInf_le ⟨_,polygon_covers hm p,hc.smul q,rfl⟩
    _ = _ := by rw [Measure.addHaar_smul_of_nonneg volume hp.le]; simp [Plane]

theorem rational_sandwich {m : ℕ} (hm : 0 < m) :
    placementArea m ≤ convexWormCoverConstant ∧
      convexWormCoverConstant ≤ ENNReal.ofReal ((1+44/(m:ℝ))^2)*placementArea m := by
  refine ⟨placementArea_le hm,(original_sandwich hm).2.trans ?_⟩
  have h : 14*Real.pi ≤ 44 := by linarith [Real.pi_lt_d4]
  gcongr

theorem constant_le_one : convexWormCoverConstant ≤ 1 := by
  let K := closedBall (0:Plane) (1/2)
  have hw : K ∈ WormCovers := by
    refine ⟨isClosed_closedBall.measurableSet,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    let mid : Time := ⟨1/2,by norm_num⟩
    refine ⟨LinearIsometryEquiv.refl ℝ Plane,f mid,by simp,?_⟩
    rintro _ ⟨t,rfl⟩
    refine ⟨f t-f mid,?_,by simp⟩
    change dist (f t-f mid) 0 ≤ 1/2
    rw [dist_zero_right,← dist_eq_norm]
    have ht : dist t mid ≤ 1/2 := by
      change |t.val-1/2| ≤ 1/2
      rw [abs_le]
      constructor <;> linarith [t.2.1,t.2.2]
    exact (by simpa using hf.dist_le_mul t mid : dist _ _ ≤ dist _ _).trans ht
  refine (sInf_le ⟨K,hw,convex_closedBall _ _,rfl⟩ : convexWormCoverConstant ≤ _).trans ?_
  rw [EuclideanSpace.volume_closedBall_fin_two]
  have hπ : ENNReal.ofReal Real.pi ≤ 4 := by
    simpa using ENNReal.ofReal_le_ofReal Real.pi_lt_four.le
  calc
    _ ≤ ENNReal.ofReal (1/2:ℝ)^2 * 4 := by gcongr
    _ = 1 := by
      rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_ofNat (n:=4),
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num

theorem precision {m : ℕ} (hm : 44 ≤ m) :
    placementArea m ≤ convexWormCoverConstant ∧
      convexWormCoverConstant ≤ placementArea m + ENNReal.ofReal (132/(m:ℝ)) := by
  have mp : 0 < m := by omega
  have h := rational_sandwich mp
  have he : 44/(m:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
  have h₂ : (1+44/(m:ℝ))^2 ≤ 1+132/(m:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 44/(m:ℝ) by positivity)
    rw [show 132/(m:ℝ) = 3*(44/m) by ring]
    nlinarith
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (1+132/(m:ℝ)) * placementArea m := by
      gcongr
    _ = placementArea m + ENNReal.ofReal (132/(m:ℝ)) * placementArea m := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,add_mul,one_mul]
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ENNReal.ofReal (132/(m:ℝ)) * 1 := by gcongr; exact h.1.trans constant_le_one
        _ = _ := mul_one _

theorem original_limit : Tendsto placementArea atTop (𝓝 convexWormCoverConstant) := by
  let factor (m : ℕ) := ENNReal.ofReal ((1+44/(m:ℝ))^2)
  have h₀ : Tendsto (fun m : ℕ => (44:ℝ)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto factor atTop (𝓝 1) := by
    simpa [factor,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds (x := (1:ℝ))).add h₀).pow 2)
  have h₂ : Tendsto (fun m : ℕ => (factor m)⁻¹) atTop (𝓝 1) := by simpa using h₁.inv
  have h₃ : Tendsto (fun m => (factor m)⁻¹ * convexWormCoverConstant) atTop
      (𝓝 convexWormCoverConstant) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_mul_const (a := convexWormCoverConstant)
      (b := 1) (Or.inr one_ne_zero)).tendsto.comp h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have h := (rational_sandwich (show 0 < m by omega)).2
    have hp : 0 < (1+44/(m:ℝ))^2 := by positivity
    change convexWormCoverConstant ≤ factor m * placementArea m at h
    calc
      _ ≤ (factor m)⁻¹ * (factor m * placementArea m) := by gcongr
      _ = _ := ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  · filter_upwards [eventually_ge_atTop 1] with m hm using placementArea_le (by omega)

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.position_coordinate
#print axioms MoserWorm.RationalTests.original_sandwich
#print axioms MoserWorm.RationalTests.rational_sandwich
#print axioms MoserWorm.RationalTests.precision
#print axioms MoserWorm.RationalTests.original_limit
