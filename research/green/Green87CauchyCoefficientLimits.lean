import Mathlib

/-! Convolution of an absolutely summable coefficient sequence with a
bounded sequence having a limit. -/

namespace Green87CauchyCoefficientLimits

open Filter Topology Finset PowerSeries

theorem transfer (A B : PowerSeries ℝ) {c L : ℝ}
    (sumA : HasSum (fun t => A.coeff t) c)
    (bounded : ∀ n, |B.coeff n| ≤ 1)
    (limit : Tendsto (fun n => B.coeff n) atTop (𝓝 L)) :
    Tendsto (fun n => (A*B).coeff n) atTop (𝓝 (c*L)) := by
  let f (n t : ℕ) : ℝ := if t ≤ n then A.coeff t*B.coeff (n-t) else 0
  have each (t : ℕ) : Tendsto (fun n => f n t) atTop (𝓝 (A.coeff t*L)) := by
    apply (tendsto_const_nhds.mul (limit.comp (tendsto_sub_atTop_nat t))).congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    simp [f,hn]
  have bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖f n t‖ ≤ ‖A.coeff t‖ := by
    apply Filter.Eventually.of_forall
    intro n t
    by_cases ht : t≤n
    · simp only [f,if_pos ht,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bounded _)
    · simp [f,ht]
  have lim := tendsto_tsum_of_dominated_convergence sumA.summable.norm each bound
  have fin (n : ℕ) : (∑' t, f n t)=(A*B).coeff n := by
    rw [tsum_eq_sum (s:=range (n+1)) (fun t ht => by simpa [f,show ¬t≤n by simpa using ht]),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl (fun t ht => by simp [f,mem_range_succ_iff.mp ht])
  simpa only [fin,(sumA.mul_right L).tsum_eq] using lim

end Green87CauchyCoefficientLimits

#print axioms Green87CauchyCoefficientLimits.transfer
