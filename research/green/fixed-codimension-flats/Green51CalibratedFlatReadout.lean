import Green51GaussianFlatReadout
import Green51FlatWindowCalibration
import Green51GaussianMidpoint

/-! # The Gaussian limit and all calibrations for the literal maximum affine dimension -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real Filter Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology

private noncomputable def clip (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  if h : x∈Set.Icc (0:ℝ) 1 then ⟨x,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {x : ℝ} (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => readout n r (p n)) atTop (𝓝 (normalCDF (-x))) := by
  have eq := valid.mono (fun n h => show (clip (p n):ℝ)=p n by simp [clip,h])
  have h := gaussian_readout hr (fun n => clip (p n)) (center.congr' (eq.mono fun n hn => by simp only [hn]))
  exact h.congr' (eq.mono fun n hn => by simp only [hn])

theorem calibrated {r : ℕ} (hr : 0< r) (x : ℝ) : ∃ p : ℕ → ℝ,
    (∀ n,p n∈Set.Icc (0:ℝ) 1) ∧
    (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget r n+x*sqrt (flatTarget r n)) ∧
    Tendsto (fun n => readout n r (p n)) atTop (𝓝 (normalCDF (-x))) := by
  obtain ⟨p,h⟩ := schedule_exists hr x
  refine ⟨fun n => p n,fun n => (p n).2,h,gaussian_readout hr p ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  rw [hn]
  simp [(sqrt_pos.mpr (target_pos hr n)).ne']

theorem midpoint {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (center : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget r n) :
    Tendsto (fun n => readout n r (p n)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [center] with n hn
    simp [hn]
  simpa only [neg_zero,normal_midpoint] using Green51FixedCodimensionFlats.original hr p valid h

theorem rank_two (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-(2*log 2/log (4/3))*dimension n)/
      sqrt ((2*log 2/log (4/3))*dimension n)) atTop (𝓝 x)) :
    Tendsto (fun n => readout n 2 (p n)) atTop (𝓝 (normalCDF (-x))) := by
  apply Green51FixedCodimensionFlats.original (by decide : 0<2) p valid
  simpa only [flatTarget,rank_two_slope] using center

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.original
#print axioms Green51FixedCodimensionFlats.calibrated
#print axioms Green51FixedCodimensionFlats.midpoint
#print axioms Green51FixedCodimensionFlats.rank_two
