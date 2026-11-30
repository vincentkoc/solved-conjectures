import Green51SamplingWindowLimit
import Green51FlatWindowCalibration

/-! # Testing a hidden fixed-codimension affine flat inside the original sumset -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Filter Finset Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology Classical Pointwise

private noncomputable def parameter (p : ℝ) : Set.Icc (0:ℝ) 1 := if u : p∈Set.Icc (0:ℝ) 1 then ⟨p,u⟩ else ⟨0,by constructor <;> norm_num⟩

theorem likelihood_mass {b r : ℕ} (room : 0< b) (h : ℕ) (A : Finset (Cube (b+r))) (live : 0< contained r A) :
    (∑ z : Fin h → Cube (b+r),density r (carriersIn r A) z)=Fintype.card (Fin h → Cube (b+r)) := by
  let D := (univ.erase 0)∩(A+A)ᶜ
  have eq : carriersIn r A=survivors r D := physical_carriers (by omega) A
  have tp : 0<(tally r D:ℝ) := by
    rw [contained_eq (by omega : r< b+r) A] at live
    exact_mod_cast live
  rw [eq]
  unfold density
  rw [←sum_div,row_sum]
  change _/((inside r)^h*(tally r D:ℝ))=_
  have ip : 0<(inside r)^h := by unfold inside;positivity
  apply (div_eq_iff (mul_pos ip tp).ne').mpr
  rw [show (Fintype.card (Fin h → Cube (b+r)):ℝ)=pop b r h by simp [Cube,pop,Fintype.card_fun,ZMod.card],←inside_mass b r h]
  ring

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (h : ℕ → ℕ) {x t δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n r (h n) (p n) δ/present n r (p n)) atTop
      (𝓝 (1-normalCDF (-(slope r*t)-x)/normalCDF (-x))) := by
  have eq := valid.mono fun n hn => show (parameter (p n):ℝ)=p n by simp [parameter,hn]
  have e := conditional_limit hr (fun n => parameter (p n)) h dp dl (center.congr' (eq.mono fun n hn => by simp only [hn])) samples
  exact e.congr' (eq.mono fun n hn => by simp only [hn])

theorem subcritical {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (h : ℕ → ℕ) {x δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 0)) :
    Tendsto (fun n => farMass n r (h n) (p n) δ/present n r (p n)) atTop (𝓝 0) := by
  simpa only [mul_zero,neg_zero,zero_sub,div_self (Green51AffineCountConcentration.cdf_positive (-x)).ne',sub_self] using
    (original hr p valid h dp dl center samples)

theorem codimension_two (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (h : ℕ → ℕ) {x t δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 2 n)/sqrt (flatTarget 2 n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget 2 n)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n 2 (h n) (p n) δ/present n 2 (p n)) atTop
      (𝓝 (1-normalCDF (-(2*log 2/log (4/3)*t)-x)/normalCDF (-x))) := by
  simpa only [rank_two_slope] using original (by decide : 0<2) p valid h dp dl center samples


theorem common_scale {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (h : ℕ → ℕ) {x t δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (dimension n/slope r)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n r (h n) (p n) δ/present n r (p n)) atTop (𝓝 (1-normalCDF (-t-x)/normalCDF (-x))) := by
  have sp := slope_pos hr
  have scale (n : ℕ) : sqrt (dimension n/slope r)*slope r=sqrt (flatTarget r n) := by
    have dp : 0≤dimension n := by unfold dimension;positivity
    rw [sqrt_div dp,flatTarget,sqrt_mul sp.le]
    have sr := (sqrt_pos.mpr sp).ne'
    calc
      _ = sqrt (dimension n)/sqrt (slope r)*(sqrt (slope r))^2 := by rw [sq_sqrt sp.le]
      _ = _ := by field_simp [sr] <;> ring
  have sc : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 (t/slope r)) := by
    apply (samples.div_const (slope r)).congr'
    exact Eventually.of_forall fun n => by change (h n:ℝ)/sqrt (dimension n/slope r)/slope r=_;rw [div_div,scale]
  have e := original hr p valid h dp dl center sc
  rwa [show slope r*(t/slope r)=t by field_simp [sp.ne']] at e

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.likelihood_mass
#print axioms Green51HiddenQuotientExperiments.original
#print axioms Green51HiddenQuotientExperiments.subcritical
#print axioms Green51HiddenQuotientExperiments.codimension_two
#print axioms Green51HiddenQuotientExperiments.common_scale
