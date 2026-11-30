import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Reciprocal-sum bounds for simultaneous factors one modulo the same integer. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real
open scoped Classical
noncomputable section

def positiveMultiples (X m : ℕ) := (range (X+1)).filter fun n => n≠0 ∧ m∣n

theorem positive_multiples_bound (m X : ℕ) :
    ((positiveMultiples X m).card:ℝ)*(m:ℝ)≤X := by
  change (((range (X+1)).filter _).card:ℝ)*m≤X
  rw [Nat.card_multiples']
  exact_mod_cast Nat.div_mul_le_self X m

theorem reciprocal_sum_bound (X : ℕ) : ∑ n∈Icc 1 X,(n:ℝ)⁻¹≤1+Real.log X := by
  have h := harmonic_le_one_add_log X
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h

theorem shifted_product_weight {X Y d u v : ℕ} (dy : Y≤d) (dp : 0<d) (up : 0<u) (vp : 0<v) :
    (Y:ℝ)*(positiveMultiples X ((d*u+1)*(d*v+1))).card ≤
      ((X:ℝ)*(d:ℝ)⁻¹)*(u:ℝ)⁻¹*(v:ℝ)⁻¹ := by
  let C : ℝ := (positiveMultiples X ((d*u+1)*(d*v+1))).card
  have cn : 0≤C := Nat.cast_nonneg _
  have div := positive_multiples_bound ((d*u+1)*(d*v+1)) X
  change C*(((d*u+1)*(d*v+1):ℕ):ℝ)≤X at div
  have bound : Y*d*u*v≤(d*u+1)*(d*v+1) := by
    calc _ ≤ d*d*u*v := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (d*u),Nat.zero_le (d*v)]
  have paid := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound : (↑(Y*d*u*v):ℝ)≤↑((d*u+1)*(d*v+1))) cn
  push_cast at paid div
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have ur : 0<(u:ℝ) := by exact_mod_cast up
  have vr : 0<(v:ℝ) := by exact_mod_cast vp
  change (Y:ℝ)*C≤_
  simp only [←div_eq_mul_inv]
  apply (le_div_iff₀ vr).mpr
  apply (le_div_iff₀ ur).mpr
  apply (le_div_iff₀ dr).mpr
  nlinarith only [paid,div]

#print axioms reciprocal_sum_bound
#print axioms shifted_product_weight
end
end CunninghamChain.JonesFactorCounting
