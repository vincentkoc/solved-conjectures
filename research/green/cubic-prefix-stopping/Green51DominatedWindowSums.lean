import Mathlib.Analysis.Normed.Group.Tannery

/-! # summation of finite probability windows with a summable bound -/

open scoped Pointwise

open Filter Finset
open scoped Topology BigOperators

namespace Green51CubicStoppingTimes

theorem diagonal_sums {f : ℕ → ℕ → ℝ} {g bound : ℕ → ℝ} (a : ℕ)
    (hs : Summable bound) (each : ∀ k, Tendsto (fun j => f j k) atTop (𝓝 (g k)))
    (major : ∀ j k, |f j k| ≤ bound k) :
    Tendsto (fun j => ∑ k∈range (j+a),f j k) atTop (𝓝 (∑' k,g k)) := by
  let p (j k : ℕ) := if k < j+a then f j k else 0
  have hab (k : ℕ) : Tendsto (fun j => p j k) atTop (𝓝 (g k)) := by
    apply (each k).congr'
    filter_upwards [eventually_gt_atTop k] with j hj
    simp [p,show k < j+a by omega]
  have hb : ∀ᶠ j : ℕ in atTop, ∀ k, ‖p j k‖ ≤ bound k := by
    apply Filter.Eventually.of_forall
    intro j k
    have pos := (abs_nonneg (f j k)).trans (major j k)
    dsimp [p]
    split_ifs
    · simpa only [Real.norm_eq_abs] using major j k
    · simpa only [norm_zero,abs_zero] using pos
  have lim := tendsto_tsum_of_dominated_convergence hs hab hb
  apply lim.congr
  intro j
  change ∑' k,p j k=∑ k∈range (j+a),f j k
  rw [tsum_eq_sum (s := range (j+a)) (fun k hk => by simpa [p,mem_range.mp] using
    (if_neg (show ¬ k < j+a from fun ht => hk (mem_range.mpr ht)) : p j k=0))]
  apply sum_congr rfl
  intro k hk
  simp [p,mem_range.mp hk]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.diagonal_sums
