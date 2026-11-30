import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! The weighted contribution of subsets with at least two members is quadratic. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySubsetBudget

theorem quadratic (S : Finset ℕ) {a : ℝ} (ha : 0≤a) (small : (S.card:ℝ)*a≤1/2) :
    ∑ D∈S.powerset,(if 2≤D.card then a^D.card else 0) ≤ 2*((S.card:ℝ)*a)^2 := by
  let y := (S.card:ℝ)*a
  have hy : 0≤y := mul_nonneg (Nat.cast_nonneg _) ha
  let f (k : ℕ) := if 2≤k then y^k else 0
  have nonneg (k : ℕ) : 0≤f k := by dsimp [f];split <;> positivity
  have H (k : ℕ) : S.card.choose k • (if 2≤k then a^k else 0)≤f k := by
    by_cases h : 2≤k
    · simp only [f,if_pos h,nsmul_eq_mul,y,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
      exact_mod_cast Nat.choose_le_pow S.card k
    · simp [f,h]
  rw [sum_powerset_apply_card (fun k => if 2≤k then a^k else 0)]
  apply (sum_le_sum (fun k _ => H k)).trans
  let N := S.card+1
  have grow : range N⊆range (2+N) := range_mono (by omega)
  apply (sum_le_sum_of_subset_of_nonneg grow (fun k _ _ => nonneg k)).trans
  rw [sum_range_add]
  have first : ∑ k∈range 2,f k=0 := by norm_num [sum_range_succ,f]
  rw [first,zero_add]
  have step (k : ℕ) : f (2+k)≤y^2*(1/2)^k := by
    simp only [f,show 2≤2+k by omega,if_true,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy small _) (sq_nonneg _)
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1))
  have finite := geo.summable.sum_le_tsum (range N) (fun n _ => by positivity)
  rw [geo.tsum_eq] at finite
  norm_num at finite
  apply (sum_le_sum (fun k _ => step k)).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left finite (sq_nonneg y)).trans_eq (by ring)

#print axioms quadratic
end Arxiv.«2501.03234».ThetaHardySubsetBudget
