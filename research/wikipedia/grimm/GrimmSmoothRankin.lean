import GrimmSmoothIntervals
import Mathlib.NumberTheory.EulerProduct.Basic

/-! Rankin's bound for positive smooth integers on the campaign pin. -/
namespace Grimm.SmoothIntervals
open Finset Real

noncomputable def powerWeight (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-s)
  map_one' := by simp
  map_mul' m n := by simp [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

theorem rankin (X k : ℕ) {s : ℝ} (hs : 0 < s) :
    ((Nat.smoothNumbersUpTo X k).card:ℝ) ≤
      (X:ℝ)^s * ∏ p ∈ k.primesBelow, (1 - (p:ℝ)^(-s))⁻¹ := by
  classical
  let B := Nat.smoothNumbersUpTo X k
  let e : B ↪ k.smoothNumbers :=
    ⟨fun n => ⟨n.val,(mem_filter.mp n.property).2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : k.smoothNumbers => z.val) h)⟩
  let D := B.attach.map e
  have hnorm {p : ℕ} (hp : p.Prime) : ‖powerWeight s p‖ < 1 := by
    change ‖(p:ℝ)^(-s)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),Real.rpow_neg (Nat.cast_nonneg p)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs)
  have series := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f:=powerWeight s) hnorm k).2
  have sumle := sum_le_hasSum D (fun (n : k.smoothNumbers) _ =>
    show 0 ≤ powerWeight s n by change 0 ≤ (n.val:ℝ)^(-s); positivity) series
  have each (n : k.smoothNumbers) (hn : n ∈ D) : 1 ≤ (X:ℝ)^s * powerWeight s n := by
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hn
    have pos : 0 < b.val := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (mem_filter.mp b.property).2)
    have le : b.val ≤ X := mem_range_succ_iff.mp (mem_filter.mp b.property).1
    change 1 ≤ (X:ℝ)^s * (b.val:ℝ)^(-s)
    rw [Real.rpow_neg (Nat.cast_nonneg b.val),←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos (by exact_mod_cast pos) _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le) hs.le
  have b := sum_le_sum (s:=D) each
  rw [←mul_sum] at b
  have c := b.trans (mul_le_mul_of_nonneg_left sumle (Real.rpow_nonneg (Nat.cast_nonneg X) s))
  simpa [D,B,powerWeight] using c

#print axioms Grimm.SmoothIntervals.rankin
end Grimm.SmoothIntervals
