import Green51TwoAtomMultiplicity
import Green51FlatWindowCalibration

/-! # Relative concentration and the two-atom correction for random binary sumsets -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Classical Topology

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    ∀ ε>0,Tendsto (fun n => jointFailure n r (p n) ε/present n r (p n)) atTop (𝓝 0) :=
  fun _ ep => conditional_relative hr p ep center

theorem two_atoms {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    (∀ ε>0,Tendsto (fun n => markFailure n r (p n) (limitingScale r) ε) atTop (𝓝 0)) ∧
    (∀ t : ℝ,t≠0 → t≠log (limitingScale r) →
      Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n r A)) atTop
        (𝓝 (atomTail (normalCDF (-x)) (log (limitingScale r)) t))) :=
  ⟨fun _ ep => fixed_mark hr p ep center,fun _ nz away => residual_tail hr p nz away center⟩

theorem hyperplanes (p : ℕ → Set.Icc (0:ℝ) 1) {t : ℝ} (tp : 0< t) (small : t< log 4)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n 1 A)) atTop (𝓝 (1/2)) := by
  have away : t≠log (limitingScale 1) := by rw [limiting_scale_one];exact small.ne
  have h := residual_tail (r:=1) (by decide) p tp.ne' away center
  simpa only [atomTail,limiting_scale_one,if_pos small,if_neg (not_lt.mpr tp.le),one_mul,zero_mul,add_zero,
    neg_zero,normal_midpoint] using h

theorem calibrated {r : ℕ} (hr : 0< r) (x : ℝ) :
    ∃ p : ℕ → Set.Icc (0:ℝ) 1,
      Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x) ∧
      ∀ ε>0,Tendsto (fun n => jointFailure n r (p n) ε/present n r (p n)) atTop (𝓝 0) := by
  obtain ⟨p,eqn⟩ := schedule_exists hr x
  have center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eqn] with n hn
    rw [hn,add_sub_cancel_left,mul_div_cancel_right₀ _ (sqrt_pos.mpr (target_pos hr n)).ne']
  exact ⟨p,center,original hr p center⟩

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.original
#print axioms Green51AffineCountConcentration.two_atoms
#print axioms Green51AffineCountConcentration.hyperplanes
#print axioms Green51AffineCountConcentration.calibrated
