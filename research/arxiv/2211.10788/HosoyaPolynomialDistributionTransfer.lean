import HosoyaPolynomialDistributionBounds

/-! Removing the prime divisors shared with the Hosoya progression preserves
any continuous limiting distribution on any scale tending to infinity. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Polynomial Filter Topology
noncomputable section

theorem continuous_law_iff (f : ℤ[X]) (fn : f≠0) (d : ℕ) (dp : 0<d)
    (offset : ℕ→ℕ) (a b : ℕ→ℝ) (grows : Tendsto b atTop atTop)
    (G : ℝ→ℝ) (cont : Continuous G) :
    (∀ t : ℝ, Tendsto (fun X : ℕ => empiricalCDF X (factorCount f) (a X+t*b X)) atTop (𝓝 (G t))) ↔
    (∀ t : ℝ, Tendsto (fun X : ℕ => empiricalCDF X (missingCount f (offset X) d) (a X+t*b X)) atTop (𝓝 (G t))) := by
  obtain ⟨C,_,both⟩ := cdf_compare f fn d dp
  let F (t : ℝ) (X : ℕ) := empiricalCDF X (factorCount f) (a X+t*b X)
  let M (t : ℝ) (X : ℕ) := empiricalCDF X (missingCount f (offset X) d) (a X+t*b X)
  change (∀ t, Tendsto (F t) atTop (𝓝 (G t))) ↔ ∀ t, Tendsto (M t) atTop (𝓝 (G t))
  have le (t : ℝ) : ∀ᶠ X in atTop, F t X≤M t X := by
    filter_upwards [eventually_ge_atTop 2] with X high
    exact (both (offset X) X high (a X+t*b X) 1 (by norm_num)).1
  have shift (t h : ℝ) (hp : 0<h) : ∀ᶠ X in atTop, M t X≤F (t+h) X+C/(h*b X) := by
    filter_upwards [eventually_ge_atTop 2,grows.eventually_gt_atTop 0] with X high bp
    have bound := (both (offset X) X high (a X+t*b X) (h*b X) (mul_pos hp bp)).2
    simpa only [M,F,add_mul,add_assoc] using bound
  have vanish (h : ℝ) (hp : 0<h) : Tendsto (fun X => C/(h*b X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grows.const_mul_atTop hp)
  constructor
  · intro law t
    apply tendsto_order.mpr
    constructor
    · intro l lt
      filter_upwards [(law t).eventually_const_lt lt,le t] with X h e using h.trans_le e
    · intro u gt
      obtain ⟨δ,pos,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=t)) (u-G t) (by linarith)
      let h := δ/2
      have hp : 0<h := half_pos pos
      have dist : dist (t+h) t<δ := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hp];exact half_lt_self pos
      have l := (abs_lt.mp (show |G (t+h)-G t|<u-G t by simpa only [Real.dist_eq] using near dist)).2
      have cv := (law (t+h)).add (vanish h hp)
      rw [add_zero] at cv
      filter_upwards [cv.eventually_lt_const (by linarith : G (t+h)<u),shift t h hp] with X hi bound
      exact bound.trans_lt hi
  · intro law t
    apply tendsto_order.mpr
    constructor
    · intro l lt
      obtain ⟨δ,pos,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=t)) (G t-l) (by linarith)
      let h := δ/2
      have hp : 0<h := half_pos pos
      have dist : dist (t-h) t<δ := by
        rw [Real.dist_eq,show t-h-t = -h by ring,abs_neg,abs_of_pos hp];exact half_lt_self pos
      have g := (abs_lt.mp (show |G (t-h)-G t|<G t-l by simpa only [Real.dist_eq] using near dist)).1
      have cv := (law (t-h)).sub (vanish h hp)
      rw [sub_zero] at cv
      filter_upwards [cv.eventually_const_lt (by linarith : l<G (t-h)),shift (t-h) h hp] with X lo bound
      rw [sub_add_cancel] at bound
      exact lo.trans_le (sub_le_iff_le_add.mpr bound)
    · intro u gt
      filter_upwards [(law t).eventually_lt_const gt,le t] with X h e using e.trans_lt h

#print axioms continuous_law_iff
end
end Arxiv.«2211.10788».PolynomialEscape
