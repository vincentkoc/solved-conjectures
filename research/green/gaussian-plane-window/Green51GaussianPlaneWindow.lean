import Green51GaussianWindowCalibration
import Green51GaussianMidpoint
import Green51PhysicalGaussianPlaneWindow
import Green51SamplingWindowTransfer

/-! # The Gaussian transition for affine hyperplanes in a Bernoulli binary sumset -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Real Filter Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Topology

private noncomputable def parameter (r : ℝ) : Set.Icc (0:ℝ) 1 :=
  if h : r∈Set.Icc (0:ℝ) 1 then ⟨r,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-dimension n)/sqrt (dimension n)) atTop (𝓝 x)) :
    Tendsto (fun n => source_probability n (p n)) atTop (𝓝 (normalCDF (-x))) := by
  have eq := valid.mono (fun n h => show (parameter (p n):ℝ)=p n by simp [parameter,h])
  have h := physical_limit (fun n => parameter (p n)) (center.congr' (eq.mono fun n hn => by simp only [hn]))
  exact h.congr' (eq.mono fun n hn => by simp only [hn])

theorem sampling (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) {y : ℝ}
    (window : Tendsto (fun n => sqrt (dimension n)*(pairs n*(p n)^2-threshold n)) atTop (𝓝 y)) :
    Tendsto (fun n => source_probability n (p n)) atTop (𝓝 (normalCDF y)) := by
  have eq := valid.mono (fun n h => show (parameter (p n):ℝ)=p n by simp [parameter,h])
  have loglim := vacancy_window (fun n => parameter (p n)) (window.congr' (eq.mono fun n hn => by simp only [hn]))
  simpa only [neg_neg] using original p valid (loglim.congr' (eq.mono fun n hn => by simp only [hn]))

theorem calibrated (x : ℝ) : ∃ p : ℕ → ℝ,
    (∀ n,p n∈Set.Icc (0:ℝ) 1) ∧ (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=dimension n+x*sqrt (dimension n)) ∧
    Tendsto (fun n => source_probability n (p n)) atTop (𝓝 (normalCDF (-x))) := by
  obtain ⟨p,hit⟩ := calibrated_parameters x
  refine ⟨fun n => p n,fun n => (p n).2,hit,physical_limit p ?_⟩
  apply (target_center x).congr'
  filter_upwards [hit] with n h
  rw [h]

theorem midpoint (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=dimension n) :
    Tendsto (fun n => source_probability n (p n)) atTop (𝓝 (1/2)) := by
  have center : Tendsto (fun n => (hole_mean n (p n)-dimension n)/sqrt (dimension n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mean] with n eq
    simp [eq]
  simpa only [neg_zero,normal_midpoint] using original p valid center

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.original
#print axioms Green51GaussianPlaneWindow.sampling
#print axioms Green51GaussianPlaneWindow.calibrated
#print axioms Green51GaussianPlaneWindow.midpoint
