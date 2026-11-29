import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib

/-! Separability of every shifted Dickson polynomial away from its two critical values. -/
namespace Arxiv.«2211.10788».DicksonModels
open Polynomial
noncomputable section

private def S (a : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => X*S a (n+1)-C a*S a n

private theorem step (a : ℚ) (n : ℕ) : S a (n+2)=X*S a (n+1)-C a*S a n := rfl

private theorem consecutive (a : ℚ) (n : ℕ) :
    dickson 1 a n=2*S a (n+1)-X*S a n ∧
    dickson 1 a (n+1)=X*S a (n+1)-2*C a*S a n := by
  induction n with
  | zero => norm_num [dickson_zero,dickson_one,S]
  | succ n ih =>
    change dickson 1 a (n+1)=2*S a (n+2)-X*S a (n+1) ∧
      dickson 1 a (n+2)=X*S a (n+2)-2*C a*S a (n+1)
    rw [dickson_add_two,ih.1,ih.2,step]
    constructor <;> ring

private theorem derivative (a : ℚ) (n : ℕ) :
    (dickson 1 a n).derivative = C (n:ℚ)*S a n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [dickson_zero,S]
  | one => simp [dickson_one,S]
  | more n prev next =>
    rw [dickson_add_two,derivative_sub,derivative_mul,derivative_mul,derivative_X,derivative_C,
      prev,next,(consecutive a n).2,step]
    push_cast
    simp only [map_add,map_one,Polynomial.C_ofNat]
    ring

private theorem wronskian (a : ℚ) (n : ℕ) :
    (S a (n+1))^2-X*S a n*S a (n+1)+C a*(S a n)^2=C a^n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    change (S a (n+2))^2-X*S a (n+1)*S a (n+2)+C a*(S a (n+1))^2=C a^(n+1)
    rw [step,pow_succ (C a) n,←ih]
    ring

/-- The two critical values satisfy c²=4aⁿ. -/
theorem shifted_separable (a c : ℚ) {n : ℕ} (hn : 0<n) (hc : 4*a^n-c^2 ≠ 0) :
    (dickson 1 a n-C c).Separable := by
  let P := dickson 1 a n
  have disc : P^2-(X^2-4*C a)*(S a n)^2=4*(C a)^n := by
    rw [←wronskian a n]
    dsimp [P]
    rw [(consecutive a n).1]
    ring
  let B := -((X^2-4*C a)*S a n*C (n:ℚ)⁻¹)
  have cert : (P+C c)*(P-C c)+B*(P-C c).derivative=C (4*a^n-c^2) := by
    have hd : P.derivative=C (n:ℚ)*S a n := derivative a n
    have hn' : (C ((n:ℚ)⁻¹):ℚ[X])*C (n:ℚ)=1 := by
      rw [←C_mul,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),C_1]
    dsimp only [B]
    rw [derivative_sub,derivative_C,sub_zero,hd]
    simp only [map_sub,map_mul,map_pow,Polynomial.C_ofNat]
    linear_combination disc - (X^2-4*C a)*(S a n)^2*hn'
  refine ⟨C (4*a^n-c^2)⁻¹*(P+C c),C (4*a^n-c^2)⁻¹*B,?_⟩
  calc
    _ = C (4*a^n-c^2)⁻¹*((P+C c)*(P-C c)+B*(P-C c).derivative) := by dsimp [P]; ring
    _ = 1 := by rw [cert,←C_mul,inv_mul_cancel₀ hc,C_1]

#print axioms shifted_separable
end
end Arxiv.«2211.10788».DicksonModels
