import Green51FixedCountAffineRank
import Green51PolynomialConditionedLevels

/-! # The limiting rank at a fixed excess number of omissions -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Filter
open scoped Classical Topology Pointwise

def levelCount (b n : ℕ) := n+2+b+1

theorem level_polynomial (b : ℕ) :
    ∀ᶠ n : ℕ in atTop,(levelCount b n:ℝ)≤((b:ℝ)+2)*((n:ℝ)+2)^1 := by
  apply Filter.Eventually.of_forall
  intro n
  unfold levelCount
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) n)]

theorem repeated_draw_loss (b : ℕ) :
    Tendsto (fun n : ℕ => (levelCount b n:ℝ)^2/(2:ℝ)^(n+2)) atTop (𝓝 0) := by
  have h := (monomial_decay (levelCount b) 2 0 (level_polynomial b)).div_const 4
  simpa only [pow_zero,mul_one,zero_div,pow_add,show (2:ℝ)^2=4 by norm_num,div_div] using h

set_option maxHeartbeats 500000 in
theorem full_rank_limit (b : ℕ) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=levelCount b n) :
    Tendsto (fun n => conditional n (levelCount b n) (p n) (fun D => ¬enclosed D)) atTop (𝓝 (rankLimit b)) := by
  have poly := level_polynomial b
  have big : ∀ᶠ n : ℕ in atTop,2≤ levelCount b n :=
    Filter.Eventually.of_forall (fun n => by dsimp [levelCount];omega)
  have h := uniform_levels (levelCount b) p poly big valid mean
  have shift : Tendsto (fun n : ℕ => n+2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with n h
    omega
  have prod := (product_limit b).comp shift
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have e : 0<ε/3 := by positivity
  filter_upwards [h (ε/3) e,room_eventually (levelCount b) poly,
    (repeated_draw_loss b).eventually (gt_mem_nhds e),Metric.tendsto_nhds.mp prod (ε/3) e] with n lev room loss bound
  have h₁ := lev.2 (fun D => ¬enclosed D)
  have h₂ := (nonzero_slice_error n b room.le).trans_lt loss
  rw [Real.dist_eq] at bound ⊢
  change |finiteProduct b (n+2)-rankLimit b|<ε/3 at bound
  change |slice (sites n) (levelCount b n) (fun D => ¬enclosed D)-finiteProduct b (n+2)|<ε/3 at h₂
  calc
    _ ≤ |conditional n (levelCount b n) (p n) (fun D => ¬enclosed D)-
          slice (sites n) (levelCount b n) (fun D => ¬enclosed D)|+
        |slice (sites n) (levelCount b n) (fun D => ¬enclosed D)-rankLimit b| := abs_sub_le ..
    _ ≤ |conditional n (levelCount b n) (p n) (fun D => ¬enclosed D)-
          slice (sites n) (levelCount b n) (fun D => ¬enclosed D)|+
        (|slice (sites n) (levelCount b n) (fun D => ¬enclosed D)-finiteProduct b (n+2)|+
          |finiteProduct b (n+2)-rankLimit b|) := by
        exact add_le_add le_rfl (abs_sub_le _ (finiteProduct b (n+2)) _)
    _ < ε := by linarith only [h₁,h₂,bound]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.level_polynomial
#print axioms Green51ConditionalPlaneRanks.repeated_draw_loss
#print axioms Green51ConditionalPlaneRanks.full_rank_limit
