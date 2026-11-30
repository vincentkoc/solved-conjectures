import Green37CommonPeriodMinimum

/-! # The length-asymptotic slope of the literal arithmetic Kakeya minimum -/

open Finset Filter Green37LiteralAPWitness Green37CommonPeriodMinimum
open scoped Topology

namespace Green37LongProgressionSlope

theorem rounding (N k L : ℕ) (lp : 0 < L) (common : ∀ d ∈ directions N, d ∣ L) :
    k * weight N L ≤ L * Green37.m N k + L^2 ∧
    L * Green37.m N k ≤ k * weight N L + L^2 := by
  let sumFloor := ∑ x ∈ range L, k * divisorMax N x / L
  have lower : sumFloor ≤ Green37.m N k := floor_sum N k L lp common
  have upper : Green37.m N k ≤ sumFloor + L :=
    (Green37LiteralAPWitness.upper N k).trans (upper_floor_sum N k L lp common)
  have left : L * sumFloor ≤ k * weight N L := by
    simp only [sumFloor,weight,mul_sum]
    apply sum_le_sum
    intro x _
    have e := Nat.mod_add_div (k * divisorMax N x) L
    omega
  have right : k * weight N L ≤ L * sumFloor + L^2 := by
    calc
      k * weight N L = ∑ x ∈ range L, k * divisorMax N x := by simp only [weight,mul_sum]
      _ ≤ ∑ x ∈ range L, (L * (k * divisorMax N x / L) + L) := by
        apply sum_le_sum
        intro x _
        have e := Nat.mod_add_div (k * divisorMax N x) L
        have m := Nat.mod_lt (k * divisorMax N x) lp
        omega
      _ = L * sumFloor + L^2 := by simp [sumFloor,sum_add_distrib,mul_sum,pow_two]
  refine ⟨right.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ lower) _),?_⟩
  calc
    L * Green37.m N k ≤ L * (sumFloor + L) := Nat.mul_le_mul_left _ upper
    _ = L * sumFloor + L^2 := by ring
    _ ≤ _ := Nat.add_le_add_right left _

theorem limits (N L : ℕ) (lp : 0 < L) (common : ∀ d ∈ directions N, d ∣ L) :
    Tendsto (fun k : ℕ => (Green37.m N k : ℝ) / k) atTop (𝓝 ((weight N L : ℝ) / L)) := by
  have l : (0 : ℝ) < L := by exact_mod_cast lp
  have decay := tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)
  have left : Tendsto (fun k : ℕ => (weight N L : ℝ)/L - (L : ℝ)/k) atTop (𝓝 ((weight N L : ℝ)/L)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (weight N L : ℝ)/L)).sub decay
  have right : Tendsto (fun k : ℕ => (weight N L : ℝ)/L + (L : ℝ)/k) atTop (𝓝 ((weight N L : ℝ)/L)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (weight N L : ℝ)/L)).add decay
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have p : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have first : (k : ℝ)*weight N L ≤ L*Green37.m N k+(L:ℝ)^2 := by exact_mod_cast (rounding N k L lp common).1
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have p : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have second : (L : ℝ)*Green37.m N k ≤ k*weight N L+(L:ℝ)^2 := by exact_mod_cast (rounding N k L lp common).2
    field_simp
    nlinarith

theorem fixed_directions (N : ℕ) :
    Tendsto (fun k : ℕ => (Green37.m N k : ℝ) / k) atTop (𝓝 ((weight N (period N) : ℝ) / period N)) :=
  limits N (period N) (period_pos N) (divides_period N)

#print axioms rounding
#print axioms limits
#print axioms fixed_directions

end Green37LongProgressionSlope
