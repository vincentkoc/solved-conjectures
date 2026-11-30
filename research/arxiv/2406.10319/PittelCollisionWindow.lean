import PittelFiniteEndpoint
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The last-choice obstruction in the constant-mean-degree window -/

open Filter MeasureTheory StableMarriage
open scoped ENNReal Topology
namespace Arxiv.«2406.10319».RankCollisions

theorem endpoint_scale (n : ℕ) (p : unitInterval) :
    Real.sqrt ((p:ℝ)*(n:ℝ)^3) = n*Real.sqrt (n*(p:ℝ)) := by
  rw [show (p:ℝ)*(n:ℝ)^3 = (n:ℝ)^2*(n*(p:ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg n)]

theorem normalized_bound {n : ℕ} (hn : 0 < n) (p : unitInterval) (ε : ℝ)
    {u C : ℝ} (hu : 0 < u) (hC : n*(p:ℝ) ≤ C)
    (hgap : n*(p:ℝ) + (1-(p:ℝ))^n - (1-activeProb n p/n)^n + 3*u ≤
      (3/2-ε)*Real.sqrt (n*(p:ℝ))) :
    marketLaw n p (hyperbolaEvent n p ε) ≤ ENNReal.ofReal (((C+2)/u^2)/n) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have gap := mul_le_mul_of_nonneg_left hgap nr.le
  have eq : edgeMean n p = (n:ℝ)*(n*(p:ℝ)) := by unfold edgeMean; ring
  have bound := finite_endpoint hn p ε (z:=(n:ℝ)*u) (mul_pos nr hu) (by
    rw [endpoint_scale,eq,idleMean,absentMean]
    linarith only [gap])
  apply bound.trans
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨_,i,_,v⟩ := occupancy_bounds hn p
  have e := mul_le_mul_of_nonneg_left hC nr.le
  have b : edgeMean n p+idleMean n p+absentMean n p ≤ (C+2)*n := by
    rw [eq]; linarith only [e,i,v]
  calc
    _ ≤ ((C+2)*n)/((n:ℝ)*u)^2 := div_le_div_of_nonneg_right b (sq_nonneg _)
    _ = _ := by field_simp

theorem window_rates (p : ℕ → unitInterval) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => n*(p n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => (1-(p n:ℝ))^n) atTop (𝓝 (Real.exp (-c))) ∧
    Tendsto (fun n => (1-activeProb n (p n)/n)^n) atTop
      (𝓝 (Real.exp (Real.exp (-c)-1))) := by
  have hi : Tendsto (fun n => (1-(p n:ℝ))^n) atTop (𝓝 (Real.exp (-c))) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)*(-(p n:ℝ))) atTop (𝓝 (-c)) := by
      simpa only [mul_neg] using hc.neg
    simpa only [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto h
  have scaled : Tendsto (fun n : ℕ => (n:ℝ)*(-(activeProb n (p n)/(n:ℝ)))) atTop
      (𝓝 (Real.exp (-c)-1)) := by
    refine (hi.sub_const 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [activeProb]
    field_simp; ring
  exact ⟨hi,by simpa only [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto scaled⟩

theorem sparse_window (p : ℕ → unitInterval) (ε : ℝ) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => n*(p n:ℝ)) atTop (𝓝 c))
    (gap : c+Real.exp (-c)-Real.exp (Real.exp (-c)-1) < (3/2-ε)*Real.sqrt c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      marketLaw n (p n) (hyperbolaEvent n (p n) ε) ≤ ENNReal.ofReal (K/n) := by
  let u := ((3/2-ε)*Real.sqrt c - (c+Real.exp (-c)-Real.exp (Real.exp (-c)-1)))/4
  have hu : 0 < u := by dsimp [u]; linarith
  have c0 : 0 ≤ c := le_of_tendsto_of_tendsto' tendsto_const_nhds hc fun n =>
    mul_nonneg (Nat.cast_nonneg n) (p n).2.1
  refine ⟨(c+1+2)/u^2, by positivity, ?_⟩
  obtain ⟨hi,hv⟩ := window_rates p hc
  have strict : c+Real.exp (-c)-Real.exp (Real.exp (-c)-1)+3*u < (3/2-ε)*Real.sqrt c := by
    dsimp [u]; linarith
  have ev := Filter.Tendsto.eventually_lt
    (((hc.add hi).sub hv).add_const (3*u)) (hc.sqrt.const_mul (3/2-ε)) strict
  filter_upwards [ev,hc.eventually_lt_const (show c<c+1 by linarith),
    eventually_gt_atTop 0] with n h b hn
  exact normalized_bound hn (p n) ε hu b.le h.le

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.endpoint_scale
#print axioms Arxiv.«2406.10319».RankCollisions.normalized_bound
#print axioms Arxiv.«2406.10319».RankCollisions.window_rates
#print axioms Arxiv.«2406.10319».RankCollisions.sparse_window
