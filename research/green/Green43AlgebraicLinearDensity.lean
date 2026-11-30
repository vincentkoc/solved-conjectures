import Green43AlgebraicPowerSieve
import Green43AlgebraicCoefficientHeight

/-! # The linear-density variant on polynomial-root residue assignments -/

namespace Green43AlgebraicLinearDensity

open Filter Finset Polynomial Real Green43 Green43AlgebraicPrimeBands
  Green43AlgebraicPowerSieve Green43AlgebraicCoefficientHeight
open scoped Classical Topology

/-- Degree and coefficient growth are fixed; the polynomial and the choice of its
root modulo each prime can vary with the entire instance. -/
theorem bounded_polynomial {α β : ℝ} (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (d h : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℤ) (F : ℤ[X]),
      F ≠ 0 → F.natDegree ≤ d → (∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) →
      (∀ p : ℕ, p.Prime → (N : ℝ)^α ≤ p → (p : ℝ) < (N : ℝ)^β → (p : ℤ) ∣ F.eval (a p)) →
      c*N ≤ sievedCard N a ((N : ℝ)^α) ((N : ℝ)^β) := by
  obtain ⟨c,cp,all⟩ := power_windows ha hab hb (D := ((h+d+1 : ℕ):ℝ)) (by positivity) d
  refine ⟨c,cp,?_⟩
  filter_upwards [all,eventually_ge_atTop (d+1),eventually_ge_atTop 2] with N hpow hN hN2
  intro a F nz degree coeff fit
  apply hpow a F nz degree (fun n hn ne => log_height hN F degree coeff hn ne)
  intro p hp
  obtain ⟨pr,pl,ph⟩ := (mem_band (by positivity) (by positivity)).mp hp
  apply fit _ pr pl.le
  exact ph.trans_lt (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1<N))
    (by linarith))

theorem canonical (d h : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (a : ℕ → ℤ) (F : ℤ[X]), F ≠ 0 → F.natDegree ≤ d →
    (∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) →
    (∀ p : ℕ, p.Prime → (N : ℝ)^(0.51:ℝ) ≤ p → (p : ℝ) < (N : ℝ)^(0.52:ℝ) →
      (p : ℤ) ∣ F.eval (a p)) →
    c*N ≤ sievedCard N a ((N : ℝ)^(0.51:ℝ)) ((N : ℝ)^(0.52:ℝ)) :=
  bounded_polynomial (by norm_num) (by norm_num) (by norm_num) d h

end Green43AlgebraicLinearDensity

#print axioms Green43AlgebraicLinearDensity.bounded_polynomial
#print axioms Green43AlgebraicLinearDensity.canonical
