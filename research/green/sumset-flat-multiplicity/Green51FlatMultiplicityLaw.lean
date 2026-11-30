import Green51ConditionalMultiplicityLaw
import Green51PolynomialMultiplicityErrors

/-! # The number of fixed-codimension affine flats in the original binary sumset -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Real Green51GrowingOmissionLaw Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology

private noncomputable def unitProb (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  if h : x∈Set.Icc (0:ℝ) 1 then ⟨x,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {x : ℝ} (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    {y : ℝ} (yp : 0< y) : Tendsto (fun n => tail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (normalCDF (-y/gain r-x))) := by
  have eq := valid.mono fun n h => show (unitProb (p n):ℝ)=p n by simp [unitProb,h]
  have lim := scaled_tail hr (fun n => unitProb (p n)) yp (center.congr' (eq.mono fun n h => by simp only [h]))
  exact lim.congr' (eq.mono fun n h => by simp only [h])

theorem conditional {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 0))
    {y : ℝ} (yp : 0< y) : Tendsto (fun n => conditionalTail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (2*normalCDF (-y/gain r))) := by
  have eq := valid.mono fun n h => show (unitProb (p n):ℝ)=p n by simp [unitProb,h]
  have lim := conditional_midpoint hr (fun n => unitProb (p n)) yp (center.congr' (eq.mono fun n h => by simp only [h]))
  exact lim.congr' (eq.mono fun n h => by simp only [h])

theorem calibrated {r : ℕ} (hr : 0< r) (x : ℝ) : ∃ p : ℕ → ℝ,
    (∀ n,p n∈Set.Icc (0:ℝ) 1) ∧ (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget r n+x*sqrt (flatTarget r n)) ∧
    ∀ y : ℝ,0< y → Tendsto (fun n => tail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (normalCDF (-y/gain r-x))) := by
  obtain ⟨p,hit⟩ := schedule_exists hr x
  refine ⟨fun n => p n,fun n => (p n).2,hit,fun y yp => scaled_tail hr p yp ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hit] with n h
  simp [h,(sqrt_pos.mpr (target_pos hr n)).ne']

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.original
#print axioms Green51FlatMultiplicityLaw.conditional
#print axioms Green51FlatMultiplicityLaw.calibrated
