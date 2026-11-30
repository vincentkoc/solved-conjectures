import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Three equally spaced macroscopic deletions cannot share the same first-order slope -/

open scoped Pointwise

open Real
namespace Green51HereditaryEditRadius

theorem secant_mismatch {lam u : ℝ} (pos : 0<lam) (up : 0<u)
    (a : exp (-(lam*(1-u)^2))=exp (-lam)*(1+2*lam*u))
    (b : exp (-(lam*(1-2*u)^2))=exp (-lam)*(1+2*lam*(2*u)))
    (c : exp (-(lam*(1-3*u)^2))=exp (-lam)*(1+2*lam*(3*u))) : False := by
  have rel : exp (-lam)*exp (-(lam*(1-2*u)^2))^3=exp (-(lam*(1-u)^2))^3*exp (-(lam*(1-3*u)^2)) := by
    rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]
    congr 1
    push_cast
    ring
  rw [a,b,c] at rel
  let x := 2*lam*u
  have xp : 0<x := by dsimp [x];positivity
  have scale : exp (-lam)^4*(1+2*x)^3=exp (-lam)^4*((1+x)^3*(1+3*x)) := calc
    _ = exp (-lam)*(exp (-lam)*(1+2*lam*(2*u)))^3 := by dsimp [x];ring
    _ = _ := rel
    _ = _ := by dsimp [x];ring
  have h := mul_left_cancel₀ (pow_ne_zero 4 (exp_ne_zero (-lam))) scale
  nlinarith only [h,pow_pos xp 3,pow_pos xp 4]

theorem nontangent {lam θ : ℝ} (lp : 0<lam) (tp : 0<θ) : ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ρ<θ ∧
    exp (-(lam*(1-ρ)^2)) ≠ exp (-lam)*(1+2*lam*ρ) := by
  by_contra! all
  let u := min θ 1/4
  have up : 0<u := by dsimp [u];positivity
  have small : 4*u≤1 := by dsimp [u];linarith only [min_le_right θ 1]
  have bounded : 4*u≤θ := by dsimp [u];linarith only [min_le_left θ 1]
  exact secant_mismatch lp up (all u up (by linarith) (by linarith))
    (all (2*u) (by positivity) (by linarith) (by linarith)) (all (3*u) (by positivity) (by linarith) (by linarith))

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.secant_mismatch
#print axioms Green51HereditaryEditRadius.nontangent
