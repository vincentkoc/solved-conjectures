import Green33BasisComplementEnergyTradeoff

/-! Absolute mixed surplus for a growing family with bounded self-sum cost. -/

namespace Green33ComplementEnergy

open Finset Green33MixedKernel
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem forced_overcoverage (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fiber : ∀ z,(univ.filter (fun x : G => x+x=z)).card ≤ k)
    (t : ℝ) (ht : 1 ≤ t)
    (basis : (B.card:ℝ)^2+B.card-2*Fintype.card G ≤ t*B.card)
    (large : 65536*(((k:ℝ)+1)*t^4)<B.card) :
    (B.card:ℝ)^4 ≤ 65536*t^2*((B.card:ℝ)*C.card-Fintype.card G)^3 := by
  let e := (B.card:ℝ)*C.card-Fintype.card G
  have kt : 0 ≤ ((k:ℝ)+1)*t^4 := by positivity
  have bp : 0 < (B.card:ℝ) := by linarith only [large,kt]
  have wide : 1 ≤ e/(B.card:ℝ) := by
    by_contra! small
    have strict := (div_lt_iff₀ bp).mp small
    have bound := cover_cost_when_basis_is_small B C BB BC k fiber t 1 ht le_rfl basis
      (le_of_lt strict) large
    have mono : t^2 ≤ ((k:ℝ)+1)*t^4 :=
      (pow_le_pow_right₀ ht (show 2 ≤ 4 by decide)).trans <|
        le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans ht) _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith only [bound,large,mono]
  have bound := cover_cost_when_basis_is_small B C BB BC k fiber t (e/B.card) ht wide basis
    (by change e ≤ e/(B.card:ℝ)*B.card; rw [div_mul_cancel₀ _ bp.ne']) large
  rw [div_pow] at bound
  have z := mul_le_mul_of_nonneg_right bound (pow_nonneg bp.le 3)
  change (B.card:ℝ)^4 ≤ 65536*t^2*e^3
  calc
    _ = (B.card:ℝ)*(B.card:ℝ)^3 := by ring
    _ ≤ _ := z
    _ = _ := by rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ bp.ne')]

#print axioms forced_overcoverage
end Green33ComplementEnergy
