import Green51ShortestCircuitCount
import Green51NearExtremalSumsets

/-! # Counting obstructions to a codimension-two subspace in a binary sumset -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51Hyperplane
open scoped BigOperators Classical Pointwise
namespace Green51CircuitTrades

theorem sumset_alternative (n s : ℕ) (A : Finset (𝔽₂ n)) (density : threshold (2 * s) < (A.dens : ℝ)) :
    (∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker,x ∈ A + A) ∨
      2 ^ (((2 * s + 3) - 1105 * (3 * n + 6 - 5 * (2 * s + 3)) - 7656) / 3) ≤
        (shortestFamily (A + A)ᶜ).card := by
  rcases Green51RowPacking.sumset_alternative n s A density with kernel | pres
  · exact Or.inl kernel
  · exact Or.inr (presentation_count _ _ _ pres)

theorem few_circuits_kernel (n s e : ℕ) (A : Finset (𝔽₂ n))
    (density : threshold (2 * s) < (A.dens : ℝ))
    (near : 3 * e + 1105 * (3 * n + 6 - 5 * (2 * s + 3)) + 7656 ≤ 2 * s + 3)
    (few : (shortestFamily (A + A)ᶜ).card < 2 ^ e) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker,x ∈ A + A := by
  rcases sumset_alternative n s A density with kernel | many
  · exact kernel
  · exact False.elim (few.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans many))

theorem asymptotic_alternative (s : ℕ → ℕ) (A : (n : ℕ) → Finset (𝔽₂ n))
    (density : ∀ᶠ n in Filter.atTop, threshold (2 * s n) < ((A n).dens : ℝ))
    (near : Filter.Tendsto
      (fun n : ℕ => ((3 * n + 6 - 5 * (2 * s n + 3) : ℕ) : ℝ) / n)
      Filter.atTop (nhds 0)) {b : ℝ} (hb : 0 ≤ b) (small : b < 1 / 5) :
    ∀ᶠ n in Filter.atTop,
      (∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker,x ∈ A n + A n) ∨
        2 ^ ⌊b * n⌋₊ ≤ (shortestFamily (A n + A n)ᶜ).card := by
  let h (n : ℕ) := 3 * n + 6 - 5 * (2 * s n + 3)
  have lim : Filter.Tendsto (fun n : ℕ => 1842 * ((h n : ℝ) / n) + 12760 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using (near.const_mul 1842).add (tendsto_natCast_atTop_atTop.const_div_atTop (12760 : ℝ))
  filter_upwards [density,lim.eventually_lt_const (show 0 < 1 - 5 * b by linarith),
      Filter.eventually_gt_atTop (0 : ℕ)] with n dense slack hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have real_room : 5 * (⌊b * n⌋₊ : ℝ) + 1842 * (h n : ℝ) + 12760 ≤ n := by
    have a := (lt_div_iff₀ pos).mp (show b * 5 < ((n : ℝ) - (1842 * (h n : ℝ) + 12760)) / n by
      field_simp [ne_of_gt pos] at slack ⊢
      linarith)
    have fl := Nat.floor_le (mul_nonneg hb pos.le)
    linarith
  have room : 5 * ⌊b * n⌋₊ + 1842 * h n + 12760 ≤ n := by exact_mod_cast real_room
  by_cases ker : ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker,x ∈ A n + A n
  · exact Or.inl ker
  right
  rcases Green51RowPacking.sumset_alternative n (s n) (A n) dense with fit | pres
  · exact False.elim (ker fit)
  have many := presentation_count _ _ _ pres
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans many
  change ⌊b * n⌋₊ ≤ (2 * s n + 3 - 1105 * h n - 7656) / 3
  have near' : 3 * n + 6 ≤ 5 * (2 * s n + 3) + h n := by dsimp [h];omega
  have big : 3 * ⌊b * n⌋₊ + 1105 * h n + 7656 ≤ 2 * s n + 3 := by omega
  omega

end Green51CircuitTrades

#print axioms Green51CircuitTrades.sumset_alternative
#print axioms Green51CircuitTrades.few_circuits_kernel
#print axioms Green51CircuitTrades.asymptotic_alternative
