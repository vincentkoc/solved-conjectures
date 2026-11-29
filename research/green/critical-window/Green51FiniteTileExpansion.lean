import Green51TileFailureMass
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A cubic error bound for the missing-direction probability -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem survival_nonneg (S : Finset V) {p : ℝ} (lo : 0≤p) (hi : p≤1) : 0≤survival S p :=
  sum_nonneg fun B _ => weight_nonneg lo hi B

theorem survival_le_one (S : Finset V) {p : ℝ} (lo : 0≤p) (hi : p≤1) : survival S p≤1 := by
  have h : 0≤mass p (failures S) := sum_nonneg fun B _ => weight_nonneg lo hi B
  linarith [mass_balance S p]

theorem tile_error (S : Finset V) (nz : 0∉S) (m : ℕ) (ord : Fintype.card V=2*m)
    {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    |(1-survival S p) - ((S.card*m:ℕ):ℝ)*p^2| ≤
      (2^(Fintype.card V) + ((S.card*m:ℕ):ℝ) * (Fintype.card V : ℝ))*p^3 := by
  let N := Fintype.card V
  let e : ℝ := ((S.card*m:ℕ):ℝ)
  have he : 0≤e := Nat.cast_nonneg _
  have hN : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hn : ((N-2:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N 2
  have powUpper : (1-p)^(N-2)≤1 := pow_le_one₀ (by linarith) (by linarith)
  have powLower : 1-(N:ℝ)*p≤(1-p)^(N-2) := by
    have t := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p) (N-2)
    rw [← sub_eq_add_neg] at t
    linarith [mul_le_mul_of_nonneg_right hn lo]
  have q := tile_remainder S nz m ord lo hi
  change e*p^2*(1-p)^(N-2) ≤ _ ∧ _ ≤ e*p^2*(1-p)^(N-2)+2^N*p^3 at q
  have pos : 0≤e*p^2 := mul_nonneg he (sq_nonneg _)
  have up := mul_le_mul_of_nonneg_left powUpper pos
  have down := mul_le_mul_of_nonneg_left powLower pos
  have b₁ : 0≤(2:ℝ)^N*p^3 := by positivity
  have b₂ : 0≤e*N*p^3 := by positivity
  change |(1-survival S p)-e*p^2|≤((2:ℝ)^N+e*N)*p^3
  apply abs_le.mpr
  constructor <;> nlinarith [q.1,q.2]

end Green51PoissonRows

#print axioms Green51PoissonRows.survival_nonneg
#print axioms Green51PoissonRows.survival_le_one
#print axioms Green51PoissonRows.tile_error
