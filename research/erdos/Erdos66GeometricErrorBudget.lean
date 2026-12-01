import Erdos66GeometricLogVariation

/-! A finite numerical budget for the weighted logarithmic error. -/

open Filter Real Finset Erdos66GeometricLogVariation
open scoped Topology

namespace Erdos66GeometricErrorBudget

noncomputable def logGap (N : ℕ) (r : ℝ) (n : ℕ) := |log n-log N| * r^n

theorem edge_summable (N : ℕ) : Summable (edge N) := by
  apply summable_of_ne_finset_zero (s:=range (N+1))
  intro n hn
  have q : ¬ n<N+1 := fun h => hn (mem_range.mpr h)
  simp [edge,show n≠0 by omega,show ¬n≤N by omega]

theorem gap_bound {N : ℕ} (hN : 0<N) {r : ℝ} (hr : 0≤r) (lt : r<1) :
    Summable (logGap N r) ∧ (∑' n,logGap N r n) ≤ 5*N+r/(1-r)^2/N := by
  have norm : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using lt
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one norm).div_const (N:ℝ)
  have major := (edge_summable N).add a.summable
  have pos (n : ℕ) : 0≤logGap N r n := mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  have cmp := fun n => pointwise hN n hr lt
  have h := major.of_nonneg_of_le pos cmp
  refine ⟨h,?_⟩
  calc
    _ ≤ ∑' n, (edge N n+(n:ℝ)*r^n/N) := h.tsum_le_tsum cmp major
    _ = _ := by rw [((edge_summable N).hasSum.add a).tsum_eq,edge_sum]

theorem envelope {g : ℕ → ℝ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => g n/log n) atTop (𝓝 c)) {ε : ℝ} (ep : 0<ε) :
    ∃ E : ℝ,0≤E ∧ ∀ n : ℕ, |g n-c*log n| ≤ E+ε*log n := by
  have ev := (Metric.tendsto_nhds.mp law ε ep).and (eventually_ge_atTop (2:ℕ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  let E := ∑ n∈range K,|g n-c*log n|
  have pos : 0≤E := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨E,pos,fun n => ?_⟩
  by_cases small : n<K
  · have le := single_le_sum (fun m (_ : m∈range K) => abs_nonneg (g m-c*log m)) (mem_range.mpr small)
    have lp : 0≤log n := by
      by_cases zero : n=0
      · simp [zero]
      · exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero zero)
    exact le.trans (le_add_of_nonneg_right (mul_nonneg ep.le lp))
  · obtain ⟨dist,large⟩ := hK n (by omega)
    have lp : 0<log n := log_pos (by exact_mod_cast (by omega : 1<n))
    rw [Real.dist_eq,div_sub' lp.ne',mul_comm (log (n:ℝ)) c,abs_div,abs_of_pos lp] at dist
    exact (le_of_lt ((div_lt_iff₀ lp).mp dist)).trans (le_add_of_nonneg_left pos)

theorem weighted_error {g : ℕ → ℝ} {E ε c : ℝ} (ep : 0≤ε)
    (h : ∀ n : ℕ, |g n-c*log n| ≤ E+ε*log n)
    {N : ℕ} (hN : 0<N) {r : ℝ} (hr : 0≤r) (lt : r<1) :
    Summable (fun n : ℕ => |g n-c*log N| * r^n) ∧
    (∑' n : ℕ, |g n-c*log N| * r^n) ≤
      (E+ε*log N)/(1-r)+(|c|+ε)*(5*N+r/(1-r)^2/N) := by
  let d := |c|+ε
  have dn : 0≤d := add_nonneg (abs_nonneg _) ep
  have ⟨gs,gb⟩ := gap_bound hN hr lt
  have base := (hasSum_geometric_of_lt_one hr lt).mul_left (E+ε*log N)
  have high := gs.hasSum.mul_left d
  have major := (base.add high).summable
  have cmp (n : ℕ) : |g n-c*log N| * r^n ≤ (E+ε*log N)*r^n+d*logGap N r n := by
    have tri : |g n-c*log N| ≤ |g n-c*log n|+|c| * |log n-log N| := by
      rw [←abs_mul]
      calc
        _ = |(g n-c*log n)+c*(log n-log N)| := congrArg abs (by ring)
        _ ≤ _ := abs_add_le _ _
    have s := mul_le_mul_of_nonneg_left (le_abs_self (log n-log N)) ep
    have point : |g n-c*log N| ≤ E+ε*log N+d* |log n-log N| := by dsimp [d];linarith [h n]
    calc
      _ ≤ (E+ε*log N+d* |log n-log N|)*r^n := mul_le_mul_of_nonneg_right point (pow_nonneg hr _)
      _ = _ := by unfold logGap;ring
  have low := major.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg (g n-c*log N)) (pow_nonneg hr n)) cmp
  refine ⟨low,?_⟩
  apply (low.tsum_le_tsum cmp major).trans
  rw [(base.add high).tsum_eq]
  simpa only [div_eq_mul_inv] using add_le_add_right (mul_le_mul_of_nonneg_left gb dn) ((E+ε*log N)*(1-r)⁻¹)

end Erdos66GeometricErrorBudget
