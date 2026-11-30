import Green43AlgebraicDyadicWeights
import Green43AlgebraicMatchedWeight
import Green43AlgebraicCoefficientHeight

/-! # The dyadic scale for polynomial-root assignments from a quantitative prime count -/

namespace Green43AlgebraicDyadicLower

open Finset Filter Polynomial Real Green43 Green43AlgebraicDyadicWeights
  Green43AlgebraicMatchedWeight Green43AlgebraicCoefficientHeight
open scoped Classical Topology

theorem lower (pop : Population) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (d h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℤ) (F : ℤ[X]),
      F ≠ 0 → F.natDegree ≤ d → (∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) →
      (∀ p : ℕ, p.Prime → (N : ℝ)^α ≤ p → (p : ℝ) < 2*(N : ℝ)^α → (p : ℤ) ∣ F.eval (a p)) →
      c*N ≤ sievedCard N a ((N : ℝ)^α) (2*(N : ℝ)^α) * log N := by
  obtain ⟨κ,kp,mass⟩ := dyadic_weight pop
  let D : ℝ := ((h+d+1:ℕ):ℝ)
  have dp : 0 < D := by dsimp [D]; positivity
  refine ⟨κ/(2*D),div_pos kp (by positivity),?_⟩
  have X := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have Y := (tendsto_rpow_atTop (by linarith : 0<1-α)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [X.eventually mass,X.eventually_ge_atTop 3,
    Y.eventually_ge_atTop (4*((d:ℝ)+1)),eventually_ge_atTop (d+1),eventually_ge_atTop 2]
    with N hm hx room hN hN2
  intro a F nz degree coeff fit
  let x := (N:ℝ)^α
  let S := integerBand ⌊x⌋₊
  have within (p : ℕ) (hp : p ∈ S) := in_window hx hp
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have rem : 4*((d:ℝ)+1)*x ≤ N := by
    have b := mul_le_mul_of_nonneg_right room (show 0 ≤ x by dsimp [x]; positivity)
    change _ ≤ (N:ℝ)^(1-α)*(N:ℝ)^α at b
    rwa [← rpow_add np, sub_add_cancel,rpow_one] at b
  have cap := weighted_lower N a x (2*x) F nz S within
    (fun p hp => fit p (within p hp).1 (within p hp).2.1 (within p hp).2.2) (fun p hp => ?_)
    (show 0 ≤ D*log N from mul_nonneg dp.le (log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
    (fun n hn ne => log_height hN F degree coeff hn ne)
  · have both := (mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/2 by positivity)).trans cap
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    linarith
  · have z : (F.natDegree:ℝ) ≤ d := by exact_mod_cast degree
    have hi : (p:ℝ) ≤ 2*x := (within p hp).2.2.le
    calc
      _ ≤ 2*((d:ℝ)+1)*(2*x) := by gcongr
      _ ≤ _ := by linarith

end Green43AlgebraicDyadicLower

#print axioms Green43AlgebraicDyadicLower.lower
