import Green88MonotoneSurfaceGrids
import Green88FullProjectionObstruction

/-! A uniform power saving with the finite-alphabet and real-exponent
conventions of Green 88. The minimizing surface and coordinate maps may vary. -/

namespace Green88AlgebraicGridPowerSaving

open Green88MonotoneSurfaceGrids Green88RealQuadraticFields Green88FullProjectionObstruction
open Arxiv.«1609.08688»

def onSurface {N : ℕ} (S : Finset (Fin 3 → Fin N)) : Prop :=
  ∃ (e : Fin 3 → Fin N → ℝ) (Q : Quad) (c : ℝ), (∀ i, StrictMono (e i)) ∧
    (∃ z, twisted Q c z ≠ 0) ∧ ∀ x ∈ S, twisted Q c (realize e x) = 0

theorem power_comparison {n m : ℕ} (hlin : m ≤ 6 * n) (hweak : m ≤ n ^ 2)
    (hstrict : 1 < n → m < n ^ 2) : m ^ 64 ≤ n ^ 127 := by
  by_cases hn : 7 ≤ n
  · calc
      m ^ 64 ≤ (6 * n) ^ 64 := Nat.pow_le_pow_left hlin _
      _ = 6 ^ 64 * n ^ 64 := mul_pow _ _ _
      _ ≤ n ^ 63 * n ^ 64 := by
        apply Nat.mul_le_mul_right
        exact le_trans (by decide : 6 ^ 64 ≤ 7 ^ 63) (Nat.pow_le_pow_left hn _)
      _ = n ^ 127 := (pow_add n 63 64).symm
  · have small : n ≤ 6 := by omega
    by_cases hone : 1 < n
    · have hm : m ≤ n ^ 2 - 1 := by have := hstrict hone; omega
      apply (Nat.pow_le_pow_left hm 64).trans
      interval_cases n <;> decide
    · interval_cases n <;> norm_num at hweak ⊢ <;> simp_all

theorem restricted {N : ℕ} {S : Finset (Fin 3 → Fin N)}
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) (hs : onSurface S) :
    (S.card : ℝ) ≤ (N : ℝ) ^ (2 - (1 : ℝ) / 64) := by
  obtain ⟨e, Q, c, he, hn, hz⟩ := hs
  have p := power_comparison (grid_bound hp e he Q c hn hz) (weak_bound hp) (fun h => strict_bound h hp)
  apply le_of_pow_le_pow_left₀ (n := 64) (by decide) (Real.rpow_nonneg (by positivity) _)
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N)]
  norm_num
  exact_mod_cast p

end Green88AlgebraicGridPowerSaving

#print axioms Green88AlgebraicGridPowerSaving.onSurface
#print axioms Green88AlgebraicGridPowerSaving.power_comparison
#print axioms Green88AlgebraicGridPowerSaving.restricted
