import Green40DensitySteps

/-! # The limiting interval of binary linear covering densities -/

open Filter Topology Green40 Green40BallVolumeGrowth Green40OptimalRedundancy Green40DensitySteps
open scoped ENNReal

namespace Green40DensityClusterInterval

/-- Infinitely many redundancy increases force a full factor of two between
the length-liminf and length-limsup densities at each positive radius. -/
theorem twice_liminf_le_limsup {r : ℕ} (hr : 0<r) : 2*f r ≤ f_all r := by
  choose u hu hj using jumps hr
  have ut : Tendsto u atTop atTop := tendsto_atTop_atTop.mpr fun n => ⟨n,fun k hk => hk.trans (hu k)⟩
  let values (k : ℕ) := (minDensity (u k) r,minDensity (u k+1) r)
  obtain ⟨⟨a,b⟩,φ,hφ,h⟩ := CompactSpace.tendsto_subseq values
  let v (k : ℕ) := u (φ k)
  have vt : Tendsto v atTop atTop := ut.comp hφ.tendsto_atTop
  have wt : Tendsto (fun k => v k+1) atTop atTop := (tendsto_add_atTop_nat 1).comp vt
  have ha : Tendsto (fun k => minDensity (v k) r) atTop (𝓝 a) := (continuous_fst.tendsto (a,b)).comp h
  have hb : Tendsto (fun k => minDensity (v k+1) r) atTop (𝓝 b) := (continuous_snd.tendsto (a,b)).comp h
  have upper : a ≤ f_all r := (MapClusterPt.of_comp (u:=fun n => minDensity n r) vt ha.mapClusterPt).le_limsup
  have lower : f r ≤ b := (MapClusterPt.of_comp (u:=fun n => minDensity n r) wt hb.mapClusterPt).liminf_le
  have left := ENNReal.Tendsto.mul (tendsto_const_nhds (x:=(2:ℝ≥0∞))) (Or.inl (by norm_num)) hb (Or.inr (by simp))
  have right := ENNReal.Tendsto.mul ((gain_limit r).comp vt) (Or.inl one_ne_zero) ha (Or.inr (by simp))
  have jump : 2*b≤a := by
    rw [←one_mul a]
    exact le_of_tendsto_of_tendsto' left right (fun k => jump_le (hj (φ k)))
  exact (mul_le_mul_of_nonneg_left lower zero_le).trans (jump.trans upper)

private lemma crossing {u : ℕ → ℝ≥0∞} {x : ℝ≥0∞} {B : ℕ} (h : u B≤x) {k : ℕ}
    (le : B≤k) : x<u k → ∃ n≥B, u n≤x ∧ x≤u (n+1) := by
  induction k,le using Nat.le_induction with
  | base => exact fun lt => (not_lt_of_ge h lt).elim
  | succ k hk ih =>
    intro lt
    by_cases prev : x<u k
    · exact ih prev
    · exact ⟨k,hk,le_of_not_gt prev,lt.le⟩

/-- Every density strictly between the two extremal limits can be approached
at upward crossings, where the ball-volume increase tends to zero relatively. -/
theorem cluster_interval (r : ℕ) (x : ℝ≥0∞) :
    MapClusterPt x atTop (fun n => minDensity n r) ↔ x∈Set.Icc (f r) (f_all r) := by
  constructor
  · exact fun hx => ⟨hx.liminf_le,hx.le_limsup⟩
  rintro ⟨lo,hi⟩
  rcases lo.eq_or_lt with eq|lt
  · rw [←eq]; exact MapClusterPt.liminf
  rcases hi.eq_or_lt with eq|gt
  · rw [eq]; exact MapClusterPt.limsup
  have low := frequently_lt_of_liminf_lt (by isBoundedDefault) lt
  have high := frequently_lt_of_lt_limsup (by isBoundedDefault) gt
  rw [frequently_atTop] at low high
  have cross (B : ℕ) : ∃ n≥B, minDensity n r≤x ∧ x ≤ minDensity (n+1) r := by
    obtain ⟨a,ha,ea⟩ := low B
    obtain ⟨b,hb,eb⟩ := high a
    obtain ⟨n,hn,l,u⟩ := crossing (u:=fun j => minDensity j r) ea.le hb eb
    exact ⟨n,ha.trans hn,l,u⟩
  choose v ge before after using cross
  have vt : Tendsto v atTop atTop := tendsto_atTop_atTop.mpr fun n => ⟨n,fun k hk => hk.trans (ge k)⟩
  have wt : Tendsto (fun n => v n+1) atTop atTop := (tendsto_add_atTop_nat 1).comp vt
  apply MapClusterPt.of_comp wt
  apply Filter.Tendsto.mapClusterPt
  have g := ENNReal.Tendsto.mul ((gain_limit r).comp vt) (Or.inl one_ne_zero)
    (tendsto_const_nhds (x:=x)) (Or.inr (by simp))
  rw [one_mul] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g after fun n =>
    (step_le r (v n)).trans (mul_le_mul_of_nonneg_left (before n) zero_le)

#print axioms twice_liminf_le_limsup
#print axioms cluster_interval
end Green40DensityClusterInterval
