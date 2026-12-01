import TelgarskyUpperSlopeWindow

/-! The shape of the logarithmic slope ratio permits a single upward threshold crossing. -/

set_option pp.fullNames true

open Set

namespace Arxiv.«0911.2077».UpperHalf

noncomputable def slopeShape (k : ℕ) (d : ℝ) : ℝ :=
  ((k : ℝ) + 3 / 2) * Real.log (1 - 4*d^2) +
    (k : ℝ) * (4*d^2)/(1 - 4*d^2) - Real.log (1 + 2*d)

noncomputable def shapeDeriv (k : ℕ) (d : ℝ) : ℝ :=
  (32*(k : ℝ)*d^3 - (2+8*d)*(1-4*d^2)) / (1-4*d^2)^2

theorem shape_derivative (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1 / 2) :
    HasDerivAt (slopeShape k) (shapeDeriv k d) d := by
  have ha : 0 < 1 - 4*d^2 := by
    nlinarith only [mul_pos (show 0 < 1 / 2 - d by linarith) (show 0 < 1 / 2 + d by linarith)]
  have hb : 0 < 1 + 2*d := by positivity
  have h1 := ((hasDerivAt_id d).pow 2).const_mul 4
  have h2 := (hasDerivAt_const d (1 : ℝ)).sub h1
  have h3 := (hasDerivAt_const d (1 : ℝ)).add ((hasDerivAt_id d).const_mul 2)
  have hr := (((h2.log ha.ne').const_mul ((k : ℝ) + 3/2)).add
    ((h1.const_mul (k : ℝ)).div h2 ha.ne')).sub (h3.log hb.ne')
  convert hr using 1 <;> try rfl
  change shapeDeriv k d = ((k : ℝ) + 3/2) * ((0-4*(2*d^1*1))/(1-4*d^2)) +
    (((k : ℝ)*(4*(2*d^1*1)))*(1-4*d^2) - ((k : ℝ)*(4*d^2))*(0-4*(2*d^1*1)))/(1-4*d^2)^2 - (0+2*1)/(1+2*d)
  unfold shapeDeriv
  have hpoly : 1 - d^2*8 + d^4*16 ≠ 0 := by
    rw [show 1 - d^2*8 + d^4*16 = (1-4*d^2)^2 by ring]
    positivity
  field_simp [ha.ne',hb.ne']
  ring_nf
  field_simp [hpoly]
  ring

theorem shape_derivative_after (k : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1 / 2)
    (hx' : 0 ≤ shapeDeriv k x) : 0 < shapeDeriv k y := by
  have xden : 0 < 1 - 4*x^2 := by
    nlinarith only [mul_pos (show 0 < 1 / 2 - x by linarith) (show 0 < 1 / 2 + x by linarith)]
  have yden : 0 < 1 - 4*y^2 := by
    nlinarith only [mul_pos (show 0 < 1 / 2 - y by linarith) (show 0 < 1 / 2 + y by linarith)]
  have hy' := hx.trans hxy
  have hdlt : 1 - 4*y^2 < 1 - 4*x^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < y + x by linarith)]
  have hrat : (2 + 8*y)/y^3 ≤ (2+8*x)/x^3 := by
    have ex (u : ℝ) (hu : 0 < u) : (2+8*u)/u^3 = 2/u^3 + 8/u^2 := by field_simp
    rw [ex _ hy',ex _ hx]
    gcongr
  unfold shapeDeriv at hx'
  have hxnum := (le_div_iff₀ (sq_pos_of_pos xden)).mp hx'
  have hxbound : (2+8*x)/x^3 * (1-4*x^2) ≤ 32*(k : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos hx 3)).mpr
    linarith only [hxnum]
  have hlt : (2+8*y)/y^3 * (1-4*y^2) < (2+8*x)/x^3 * (1-4*x^2) :=
    (mul_lt_mul_of_pos_left hdlt (by positivity)).trans_le
      (mul_le_mul_of_nonneg_right hrat xden.le)
  have h := hlt.trans_le hxbound
  rw [div_mul_eq_mul_div] at h
  apply div_pos _ (sq_pos_of_pos yden)
  linarith only [(div_lt_iff₀ (pow_pos hy' 3)).mp h]

/-- After the shape reaches any positive level it strictly increases. -/
theorem shape_above_after (k : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1/2)
    (h : 0 < slopeShape k x) : slopeShape k x < slopeShape k y := by
  have hM {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2) :
      ∃ c ∈ Ioo a b, shapeDeriv k c = (slopeShape k b - slopeShape k a)/(b-a) := by
    apply exists_hasDerivAt_eq_slope _ _ hab
    · exact fun u hu => (shape_derivative k (ha.trans hu.1) (hu.2.trans_lt hb)).continuousAt.continuousWithinAt
    · exact fun u hu => shape_derivative k (ha.trans hu.1.le) (hu.2.trans hb)
  obtain ⟨c,hc,hc'⟩ := hM le_rfl hx (hxy.trans hy)
  have hz : slopeShape k 0 = 0 := by simp [slopeShape]
  have hcpos : 0 < shapeDeriv k c := by rw [hc',hz,sub_zero,sub_zero]; positivity
  obtain ⟨u,hu,hu'⟩ := hM hx.le hxy hy
  have hpos := shape_derivative_after k hc.1 (hc.2.trans hu.1) (hu.2.trans hy) hcpos.le
  rw [hu'] at hpos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hpos)

#print axioms Arxiv.«0911.2077».UpperHalf.shape_above_after

end Arxiv.«0911.2077».UpperHalf
