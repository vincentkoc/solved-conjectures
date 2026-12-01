import Erdos478CompactBirthdayEnvelopes

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

theorem uniform_tail_band {ε : ℝ} (pe : 0 < ε) :
    ∃ R : ℕ, ∀ p ≥ R, p.Prime → R ≤ factorialMass p → ∀ t ≥ 0, fitsCurves p ε t := by
  have zL : lowerCurve 0 = 1 := by simp [lowerCurve]
  have l0 : Tendsto lowerCurve (𝓝[>] 0) (𝓝 1) :=
    zL ▸ (continuous_lower.tendsto 0).mono_left nhdsWithin_le_nhds
  have e0 : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun x : ℝ => Real.exp (-x)) := by fun_prop
    simpa only [neg_zero,Real.exp_zero] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨a,pa,la,ea⟩ := (pos.and ((l0.eventually_const_lt (show 1-ε/2<1 by linarith)).and
    (e0.eventually_const_lt (show 1-ε/2<1 by linarith)))).exists
  obtain ⟨B,hB,ub⟩ := ((eventually_ge_atTop (max 2 a)).and (upper_vanishes.eventually_lt_const pe)).exists
  have two : 2 ≤ B := (le_max_left _ _).trans hB
  have pb : 0 < B := by linarith
  obtain ⟨L,hL⟩ := uniform_mass_threshold pa la (show upperCurve a < upperCurve a+1 by linarith)
  obtain ⟨U,hU⟩ := uniform_mass_threshold pb (show lowerCurve B-1 < lowerCurve B by linarith) ub
  obtain ⟨C,hC⟩ := compact_threshold (B := B) pa pe
  refine ⟨max L (max U C),?_⟩
  intro p large pr many t nn
  have lR := le_max_left L (max U C)
  have uR := (le_max_left U C).trans (le_max_right L (max U C))
  have cR := (le_max_right U C).trans (le_max_right L (max U C))
  by_cases small : t ≤ a
  · have surv := (hL p (lR.trans large) pr (lR.trans many)).1.trans_le (tail_decreasing p small)
    have curve : lowerCurve t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have above : Real.exp (-a) ≤ upperCurve t := by
      calc
        _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (1+t)*Real.exp (-t) := by nlinarith [mul_nonneg nn (Real.exp_pos (-t)).le]
    exact ⟨by linarith,by linarith [(tail_unit p t).2]⟩
  by_cases big : B ≤ t
  · have surv := (tail_decreasing p big).trans_lt (hU p (uR.trans large) pr (uR.trans many)).2
    have below : lowerCurve B ≤ upperCurve B := by
      calc
        _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg pb.le (sub_nonneg.mpr two)])
        _ ≤ (1+B)*Real.exp (-B) := by nlinarith [mul_nonneg pb.le (Real.exp_pos (-B)).le]
    have lower := (lower_decreasing pb.le big).trans_lt (below.trans_lt ub)
    exact ⟨by linarith [(tail_unit p t).1],by linarith [upper_positive nn]⟩
  exact hC p (cR.trans large) pr (cR.trans many) t ⟨(le_of_not_ge small),(le_of_not_ge big)⟩

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.uniform_tail_band
