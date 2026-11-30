import MaxwellGapField

/-! # The canonical Coulomb potential and its vector field

The force identity also appears in Alewawa's collinear reduction, OMA pull request 19814.
Here the single-charge derivative is obtained by composing the squared distance with
the scalar function `t ↦ q / √t`.
-/

open scoped BigOperators Gradient
open InnerProductSpace

namespace Arxiv.«2607.27197».CollinearMaxwell

abbrev Space := EuclideanSpace ℝ (Fin 3)

private lemma single_derivative (q : ℝ) {x a : Space} (hx : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) ((-q / ‖x - a‖ ^ 3) • innerSL ℝ (x-a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hs : HasFDerivAt (fun y : Space => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd := (hasDerivAt_const (‖x-a‖^2) q).div (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn))
    (by simpa [Real.sqrt_sq (norm_nonneg _)] using hn)
  convert! hd.comp_hasFDerivAt x hs using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [Real.sqrt_sq (norm_nonneg _), zero_mul, zero_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    ring

/-- The canonical equilibrium equation, with the Coulomb weights written explicitly. -/
theorem mem_equilibria_iff {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) :
    x ∈ equilibria q a ↔ x ∉ Set.range a ∧ ∑ i, (q i / ‖x-a i‖^3) • (x-a i) = 0 := by
  change (x ∉ Set.range a ∧ ∇ (potential q a) x = 0) ↔ _
  by_cases hx : x ∈ Set.range a
  · simp only [hx, not_true_eq_false, false_and]
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    single_derivative (q i) (show x ≠ a i from fun h => hx ⟨i, h.symm⟩)
  have hg : HasGradientAt (potential q a) (-(∑ i, (q i / ‖x-a i‖^3) • (x-a i))) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! hd using 1
    rw [← Finset.sum_neg_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    ext v
    simp [toDual_apply_apply, innerSL_apply_apply, neg_div]
  rw [hg.gradient, neg_eq_zero]

#print axioms Arxiv.«2607.27197».CollinearMaxwell.mem_equilibria_iff
end Arxiv.«2607.27197».CollinearMaxwell
