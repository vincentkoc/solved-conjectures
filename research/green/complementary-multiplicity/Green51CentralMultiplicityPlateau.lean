import Green51PositiveAffineMultiplicity

/-! # The exact density where the elementary lower bound becomes sharp -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Real
open scoped Classical
namespace Green51AffineMultiplicity

theorem ordinary_plateau {n k b : ℕ} (hk : k ≤ 2^n) (half : 2^n ≤ 2*k) (dim : b < n) :
    capacity n k b = 2*k-2^n ↔ Green51.guaranteedMaxCosetDim n (densityLevel n (2^n-k))+b < n := by
  rw [complementary_capacity hk half]
  have pos := positive_iff (k:=2^n-k) (Nat.sub_le ..) dim
  omega

theorem hyperplane_plateau {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2^n) (half : 2^n ≤ 2*k) :
    capacity n k 1 = 2*k-2^n ↔ densityLevel n (2^n-k) ≤ Green51Hyperplane.threshold n := by
  rw [ordinary_plateau hk half (by omega)]
  have hu : densityLevel n (2^n-k) ≤ 1 := by
    have h := (density_size (n:=n) (k:=2^n-k) univ).mpr (by simp [Cube])
    simpa using h
  have h := not_congr (Green51Hyperplane.guaranteed_hyperplane_iff hn hu)
  simpa only [not_le,not_lt] using h

theorem layer_plateau {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2^n) (half : 2^n ≤ 2*k) :
    capacity n k 1 = 2*k-2^n ↔
      2^n + 2^(n%2)*((2*(n/2)).choose (n/2)) ≤ 2*k := by
  rw [hyperplane_plateau hn hk half]
  have split : (2:ℝ)^n=(2:ℝ)^(n%2)*2^(2*(n/2)) := by rw [←pow_add,Nat.mod_add_div]
  have scale : 2*(2:ℝ)^n*Green51Hyperplane.threshold n =
      (2:ℝ)^n - (2:ℝ)^(n%2)*((2*(n/2)).choose (n/2):ℝ) := by
    unfold Green51Hyperplane.threshold Green51Hyperplane.halfLayer
    rw [split]
    field_simp <;> ring
  rw [densityLevel,Nat.cast_sub hk,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  have equiv : (2:ℝ)^n-(k:ℝ) ≤ Green51Hyperplane.threshold n*2^n ↔
      (2:ℝ)^n+(2:ℝ)^(n%2)*((2*(n/2)).choose (n/2):ℝ) ≤ 2*(k:ℝ) := by
    constructor <;> intro h <;> linarith only [h,scale]
  exact equiv.trans (by exact_mod_cast Iff.rfl)

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.ordinary_plateau
#print axioms Green51AffineMultiplicity.hyperplane_plateau
#print axioms Green51AffineMultiplicity.layer_plateau
