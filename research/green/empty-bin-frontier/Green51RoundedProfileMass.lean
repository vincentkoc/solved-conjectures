import Green51BalancedPoissonTruncation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Approximating finitely many positive multiplicities by integer counts -/

open scoped Pointwise

open Finset Filter Real
namespace Green51EmptyBinFrontier
open scoped Topology
variable {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℕ)

noncomputable def rounded (W : ℕ) (i : Fin k) : ℕ := ⌊x i * (W:ℝ)⌋₊

noncomputable def weighted := ∑ i:Fin k,(c i:ℝ)*x i

noncomputable def normalized (W : ℕ) := (∑ i:Fin k,c i*rounded x W i:ℕ)/(W:ℝ)

theorem rounded_positive_limit (nn : ∀ i,0≤x i) (i : Fin k) :
    Tendsto (fun W : ℕ => (rounded x W i:ℝ)/W) atTop (𝓝 (x i)) :=
  (tendsto_nat_floor_mul_div_atTop (nn i)).comp tendsto_natCast_atTop_atTop

theorem normalized_le (nn : ∀ i,0≤x i) {W : ℕ} (wp : 0<W) :
    normalized x c W≤weighted x c := by
  have pos : (0:ℝ)<W := by exact_mod_cast wp
  unfold normalized weighted
  push_cast
  rw [sum_div]
  apply sum_le_sum
  intro i hi
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg (nn i) pos.le))

theorem normalized_limit (nn : ∀ i,0≤x i) :
    Tendsto (normalized x c) atTop (𝓝 (weighted x c)) := by
  have h := tendsto_finsetSum univ (fun i _ => (rounded_positive_limit x nn i).const_mul (c i:ℝ))
  apply h.congr'
  apply Eventually.of_forall
  intro W
  unfold normalized
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  ring

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.rounded
#print axioms Green51EmptyBinFrontier.weighted
#print axioms Green51EmptyBinFrontier.normalized
#print axioms Green51EmptyBinFrontier.normalized_le
#print axioms Green51EmptyBinFrontier.normalized_limit
#print axioms Green51EmptyBinFrontier.rounded_positive_limit
