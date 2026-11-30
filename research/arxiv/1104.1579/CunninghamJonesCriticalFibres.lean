import Mathlib

/-! Critical points and critical values of the geometric sum in every tame characteristic. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable (K : Type*) [Field K]

def geom (n : ℕ) : K[X] := ∑ i ∈ Finset.range (n+1), X^i

theorem geom_identity (n : ℕ) :
    geom K n * (X-1) = X^(n+1)-1 := geom_sum_mul ..

theorem first_identity (n : ℕ) :
    (geom K n).derivative * (X-1) + geom K n = C ((n:K)+1)*X^n := by
  have e := congrArg derivative (geom_identity K n)
  simpa [derivative_mul,derivative_X_pow] using e

theorem second_identity (n : ℕ) :
    (geom K n).derivative.derivative*(X-1)+2*(geom K n).derivative =
      C (((n:K)+1)*n)*X^(n-1) := by
  have e := congrArg derivative (first_identity K n)
  simpa [derivative_mul,derivative_X_pow,add_assoc,two_mul,C_mul,mul_assoc] using e

variable {K}
theorem critical_value {n : ℕ} {x : K} (hx : (geom K n).derivative.eval x=0) :
    (geom K n).eval x=((n:K)+1)*x^n := by
  have e := congrArg (eval x) (first_identity K n)
  simpa [hx] using e

theorem critical_equation {n : ℕ} {x : K} (hx : (geom K n).derivative.eval x=0) :
    n*x^n*x=((n:K)+1)*x^n-1 := by
  have e := congrArg (eval x) (geom_identity K n)
  simp only [eval_mul,eval_sub,eval_X,eval_one,eval_pow,critical_value hx,pow_succ] at e
  linear_combination e

theorem critical_ne_zero {n : ℕ} (hn : 0<n) {x : K} (hx : (geom K n).derivative.eval x=0) :
    x≠0 := by
  rintro rfl
  simpa [zero_pow hn.ne'] using critical_equation hx

theorem simple_critical {n : ℕ} (hn : (n:K)≠0) (hs : (n:K)+1≠0) {x : K}
    (hx : (geom K n).derivative.eval x=0) : (geom K n).derivative.derivative.eval x≠0 := by
  intro hh
  have pos : 0<n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  have e := congrArg (eval x) (second_identity K n)
  simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_one,eval_pow,hh,hx,
    zero_mul,mul_zero,add_zero] at e
  exact (mul_ne_zero (mul_ne_zero hs hn) (pow_ne_zero _ (critical_ne_zero pos hx))) e.symm

theorem critical_values_injective {n : ℕ} (hn : (n:K)≠0) (hs : (n:K)+1≠0) {x y : K}
    (hx : (geom K n).derivative.eval x=0) (hy : (geom K n).derivative.eval y=0)
    (he : (geom K n).eval x=(geom K n).eval y) : x=y := by
  rw [critical_value hx,critical_value hy] at he
  have powers := mul_left_cancel₀ hs he
  have ex := critical_equation hx
  rw [powers] at ex
  have pos : 0<n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  exact mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero _ (critical_ne_zero pos hy))) (ex.trans (critical_equation hy).symm)

#print axioms simple_critical
#print axioms critical_values_injective
end
end CunninghamChain.JonesMonodromy
