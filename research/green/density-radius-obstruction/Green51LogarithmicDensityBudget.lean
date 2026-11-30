import Green51GaussianDensityBase

/-! # Choosing the number of independent ball centres from the density -/

open scoped Pointwise

open Finset Filter Topology
namespace Green51DensityRadiusBound
open scoped Classical

theorem logarithmic_budget {q α : ℝ} (pos : 0<q) (less : q<1)
    (ha : 0<α) (small : α≤q^2) : ∃ K : ℕ,0<K ∧ α≤q^K ∧
    Real.log (1/α)/(2*(-Real.log q)) ≤ (K:ℝ) := by
  let a := -Real.log q
  let u := -Real.log α
  have a_pos : 0<a := neg_pos.mpr (Real.log_neg pos less)
  have logle := Real.log_le_log ha small
  rw [Real.log_pow] at logle
  have two : (2:ℝ)≤u/a := (le_div_iff₀ a_pos).mpr (by dsimp [a,u]; push_cast at logle; linarith)
  let K := ⌊u/a⌋₊
  have below : (K:ℝ)≤u/a := Nat.floor_le (by linarith)
  have above : u/a<(K:ℝ)+1 := Nat.lt_floor_add_one _
  have kpos : 0<K := by
    by_contra! none
    have zero : K=0 := Nat.eq_zero_of_le_zero none
    rw [zero,Nat.cast_zero] at above; linarith
  refine ⟨K,kpos,?_,?_⟩
  · apply (Real.log_le_log_iff ha (pow_pos pos K)).mp
    rw [Real.log_pow]
    have raw := (le_div_iff₀ a_pos).mp below
    dsimp [a,u] at raw; linarith
  · rw [one_div,Real.log_inv]
    change u/(2*a)≤K
    calc
      u/(2*a) = (u/a)/2 := by ring
      _ ≤ K := by linarith

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.logarithmic_budget
