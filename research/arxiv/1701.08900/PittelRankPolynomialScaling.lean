import PittelNearFullSupport
import Mathlib.Analysis.SpecialFunctions.Choose

/-! Scaling finite binomial sums by the number of admissible firm rank lists. -/

set_option pp.fullNames true
open Finset Filter Asymptotics
open scoped Topology

namespace Arxiv.«1701.08900».RankPatterns

theorem scaled_desc (j : ℕ) :
    Tendsto (fun m : ℕ => (m.descFactorial j:ℝ)/(m:ℝ)^j) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one _).mp (isEquivalent_descFactorial j)
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact pow_ne_zero _ (by exact_mod_cast (show m≠0 by omega))

theorem scaled_choose (j : ℕ) :
    Tendsto (fun m : ℕ => (m.choose j:ℝ)/(m:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
  apply ((scaled_desc j).div_const (j.factorial:ℝ)).congr
  intro m
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have h : (j.factorial:ℝ)≠0 := by positivity
  field_simp

theorem lower_scaled_choose {j d : ℕ} (h : j<d) :
    Tendsto (fun m : ℕ => (m.choose j:ℝ)/(m:ℝ)^d) atTop (𝓝 0) := by
  have h' := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow (d-j)
  rw [zero_pow (Nat.sub_ne_zero_of_lt h)] at h'
  have lim := (scaled_choose j).mul h'
  rw [mul_zero] at lim
  apply lim.congr
  intro m
  conv_rhs => rw [show d=j+(d-j) by omega,pow_add]
  ring

theorem scaled_polynomial (d : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun m : ℕ => (∑ j ∈ range (d+1), (m.choose j:ℝ)*c j)/(m:ℝ)^d)
      atTop (𝓝 (c d/d.factorial)) := by
  let v (j : ℕ) := if j=d then c d/(d.factorial:ℝ) else 0
  have each (j : ℕ) (hj : j ∈ range (d+1)) :
      Tendsto (fun m : ℕ => ((m.choose j:ℝ)/(m:ℝ)^d)*c j) atTop (𝓝 (v j)) := by
    by_cases e : j=d
    · subst j; simpa [v,div_eq_mul_inv,mul_comm] using (scaled_choose d).mul_const (c d)
    · have hj' := mem_range.mp hj
      simpa [v,e] using (lower_scaled_choose (show j<d by omega)).mul_const (c j)
  have L := tendsto_finsetSum (range (d+1)) each
  have hv : ∑ j ∈ range (d+1), v j=c d/d.factorial := by simp [v]
  rw [hv] at L
  apply L.congr
  intro m
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  ring

#print axioms Arxiv.«1701.08900».RankPatterns.scaled_polynomial

end Arxiv.«1701.08900».RankPatterns
