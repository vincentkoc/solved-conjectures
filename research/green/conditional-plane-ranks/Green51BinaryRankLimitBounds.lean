import Green51BinaryFullRankProducts

/-! # Two-sided bounds for the limiting hyperplane probability -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Filter
open scoped Topology

private theorem factor_unit (b i : ℕ) : 0≤1-(1/2:ℝ)^(b+1+i) ∧ 1-(1/2:ℝ)^(b+1+i)≤1 := by
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · have : 0≤(1/2:ℝ)^(b+1+i) := by positivity
    linarith

theorem product_unit (b d : ℕ) : 0≤ finiteProduct b d ∧ finiteProduct b d≤1 :=
  ⟨prod_nonneg (fun i _ => (factor_unit b i).1),prod_le_one (fun i _ => (factor_unit b i).1)
     (fun i _ => (factor_unit b i).2)⟩

theorem first_factor_bounds (b : ℕ) :
    (1/2:ℝ)^(b+1) ≤ 1-rankLimit b ∧ 1-rankLimit b≤(1/2:ℝ)^b := by
  have step (d : ℕ) : finiteProduct b (d+1) =
      finiteProduct b d*(1-(1/2:ℝ)^(b+1+d)) := prod_range_succ _ _
  have down (d : ℕ) : finiteProduct b (d+1)≤ finiteProduct b d := by
    rw [step];exact mul_le_of_le_one_right (product_unit b d).1 (factor_unit b d).2
  have tail (d : ℕ) : 1-finiteProduct b d≤(1/2:ℝ)^b*(1-(1/2:ℝ)^d) := by
    induction d with
    | zero => simp [finiteProduct]
    | succ d ih =>
      rw [step,pow_succ (1/2:ℝ) d,pow_add (1/2:ℝ) (b+1) d,pow_succ (1/2:ℝ) b]
      have loss := mul_nonneg (sub_nonneg.mpr (product_unit b d).2)
        (show 0≤(1/2:ℝ)^b*(1/2)*(1/2)^d by positivity)
      nlinarith
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (product_limit b)
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop 1] with d hd
    have c := (antitone_nat_of_succ_le down) hd
    simpa [finiteProduct] using (sub_le_sub_left c (1:ℝ))
  · apply le_of_tendsto' lim
    intro d
    have z := mul_nonneg (show 0≤(1/2:ℝ)^b by positivity) (show 0≤(1/2:ℝ)^d by positivity)
    linarith [tail d]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.product_unit
#print axioms Green51ConditionalPlaneRanks.first_factor_bounds
