import Green33SupportedSquareLifts
import Green33MatchedFiberStability
import Green33DistinctSlopeFibers

/-! The best coefficient for cyclic lifts confined to the eighteen-label
quotient seed, and a variance bound for their individual fiber sizes. -/
namespace Green33ForcedLift
open Finset Filter Green33QuarticSeed Green33StrictReduction
open scoped Pointwise Topology

theorem quartic_coefficient (n : ℕ+) (A : Finset (ZMod (130*n.val))) (full : A+A=univ)
    (support : ∀ a∈A, reduce130 n a∈seed) :
    18/Real.sqrt 130 ≤ (A.card:ℝ)/Real.sqrt (130*(n:ℝ)) := by
  have h := quartic_size n A full support
  have root : 0 < Real.sqrt (130*(n:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_div_iff₀ (by positivity : 0<Real.sqrt 130) root).mpr
  rw [Real.sqrt_mul (by norm_num : 0≤(130:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg 130)]

theorem quartic_variance (n : ℕ+) (A : Finset (ZMod (130*n.val))) (full : A+A=univ)
    (support : ∀ a∈A, reduce130 n a∈seed) :
    (∑ i : Fin 9, ((((part (reduce130 n) A (seedLeft i)).card:ℝ)-Real.sqrt n)^2+
      (((part (reduce130 n) A (seedRight i)).card:ℝ)-Real.sqrt n)^2)) ≤
      A.card*((A.card:ℝ)-18*Real.sqrt n) := by
  have h := matching_stability (reduce130 n) (reduce_onto n) A seed seedPairing full support
  rw [kernel_130,Fintype.card_fin] at h
  norm_num at h
  exact h

theorem width_grows : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop m] with t le
  have grow := Nat.le_mul_of_pos_left (130*t) (Nat.factorial_pos 130)
  change 130*t ≤ spacing*(130*t) at grow
  unfold width
  omega

/-- Cyclic strict bases inside the same seed support attain the lower
coefficient in the limit along the displayed square cofactors. -/
theorem supported_ratio :
    ∃ A : (t : ℕ) → Finset (ZMod (130*(width t)^2)),
      (∀ t, StrictCover (A t) ∧ ∀ a∈A t, reduce130 (squareCofactor t) a∈seed) ∧
      Tendsto (fun t:ℕ => ((A t).card:ℝ)/Real.sqrt (130*(width t:ℝ)^2))
        atTop (𝓝 (18/Real.sqrt 130)) := by
  choose A strict support low high using supported_square_lift
  refine ⟨A,fun t=>⟨strict t,support t⟩,?_⟩
  have growth : Tendsto (fun t:ℕ=>(width t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp width_grows
  have small : Tendsto (fun t:ℕ => (18*(spacing:ℝ))/(width t:ℝ)) atTop (𝓝 0) := growth.const_div_atTop _
  have upper : Tendsto (fun t:ℕ => 18+(18*(spacing:ℝ))/(width t:ℝ)) atTop (𝓝 18) := by
    simpa only [add_zero] using small.const_add 18
  have ratio : Tendsto (fun t:ℕ => ((A t).card:ℝ)/(width t:ℝ)) atTop (𝓝 18) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards with t
      have wp : 0<(width t:ℝ) := by exact_mod_cast NeZero.pos (width t)
      exact (le_div_iff₀ wp).mpr (by exact_mod_cast low t)
    · filter_upwards with t
      have wp : 0<(width t:ℝ) := by exact_mod_cast NeZero.pos (width t)
      apply (div_le_iff₀ wp).mpr
      rw [add_mul,div_mul_cancel₀ _ wp.ne']
      have h : ((A t).card:ℝ)≤18*((spacing:ℝ)+width t) := by exact_mod_cast high t
      linarith
  apply (ratio.div_const (Real.sqrt 130)).congr'
  filter_upwards with t
  rw [div_div,Real.sqrt_mul (by norm_num : 0≤(130:ℝ)),Real.sqrt_sq (Nat.cast_nonneg _),mul_comm (width t:ℝ) (Real.sqrt 130)]

#print axioms quartic_coefficient
#print axioms quartic_variance
#print axioms width_grows
#print axioms supported_ratio
end Green33ForcedLift
