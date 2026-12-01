import Erdos478MovingBirthdayWindows

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

def fitsCurves (p : ℕ) (ε t : ℝ) : Prop :=
  lowerCurve t-ε < tail p t ∧ tail p t < upperCurve t+ε

theorem compact_threshold {a B ε : ℝ} (pa : 0 < a) (pe : 0 < ε) :
    ∃ R : ℕ, ∀ p ≥ R, p.Prime → R ≤ factorialMass p → ∀ t ∈ Set.Icc a B, fitsCurves p ε t := by
  by_contra! fail
  choose p large prime many z inside bad using fail
  obtain ⟨s,hs,φ,mono,limit⟩ := isCompact_Icc.tendsto_subseq inside
  have grow : Tendsto p atTop atTop := tendsto_atTop_mono large tendsto_id
  have mass : Tendsto (fun n => factorialMass (p n)) atTop atTop := tendsto_atTop_mono many tendsto_id
  have q := moving_tail (p ∘ φ) (z ∘ φ) (pa.trans_le hs.1)
    (Eventually.of_forall (fun n => prime (φ n))) (grow.comp mono.tendsto_atTop)
    (mass.comp mono.tendsto_atTop) limit (show lowerCurve s-ε/2 < lowerCurve s by linarith)
    (show upperCurve s < upperCurve s+ε/2 by linarith)
  have d := ((continuous_lower.tendsto s).comp limit).eventually_lt_const
    (show lowerCurve s < lowerCurve s + ε/2 by linarith)
  have g := ((continuous_upper.tendsto s).comp limit).eventually_const_lt
    (show upperCurve s - ε/2 < upperCurve s by linarith)
  obtain ⟨n,⟨lo,hi⟩,cl,cu⟩ := (q.and (d.and g)).exists
  apply bad (φ n)
  simp only [Function.comp_apply] at lo hi cl cu
  exact ⟨by linarith,by linarith⟩

theorem lower_decreasing {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) : lowerCurve b ≤ lowerCurve a := by
  apply Real.exp_le_exp.mpr
  have := sq_le_sq' (by linarith : -b ≤ a) ab
  linarith

theorem upper_positive {t : ℝ} (ht : 0 ≤ t) : 0 < upperCurve t := by
  unfold upperCurve
  positivity

theorem upper_vanishes : Tendsto upperCurve atTop (𝓝 0) := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  change Tendsto (fun x : ℝ => (1+x)*Real.exp (-x)) atTop (𝓝 0)
  simpa only [add_mul,one_mul,pow_one,add_zero] using e.add h

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.compact_threshold
#print axioms Erdos478.FiberLogSurvival.upper_vanishes
