import GoormaghtighFiniteCollisionCount

/-! # The odd-length and prime counts at every real cutoff -/

namespace Goormaghtigh.OddLength
open Finset Real

/-- An explicit subpower bound for all odd-length collisions, including every prime witness. -/
theorem original_prime_count (X : ℝ) (hx : 1 ≤ X) :
    ((primeValues ⌊X⌋₊).card : ℝ) ≤ (oddValues ⌊X⌋₊).card ∧
    ((oddValues ⌊X⌋₊).card : ℝ) ≤ 32*exp (sqrt (log 2*log X)) := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have b : 0 ≤ log X := log_nonneg hx
  let z := sqrt (log X/(4*log 2))
  let m := ⌈z⌉₊
  have zp : 0 ≤ z := sqrt_nonneg _
  have zs : z^2=log X/(4*log 2) := sq_sqrt (by positivity)
  have zc : z ≤ (m:ℝ) := Nat.le_ceil _
  have mc : (m:ℝ) < z+1 := Nat.ceil_lt_add_one zp
  have ident : 2*log 2*z=sqrt (log 2*log X) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (mul_nonneg a.le b),mul_pow,zs]
    field_simp
    <;> ring
  have hxpow : X≤(2:ℝ)^(4*m^2) := by
    apply (log_le_log_iff (zero_lt_one.trans_le hx) (by positivity)).mp
    rw [log_pow];push_cast
    have zm := pow_le_pow_left₀ zp zc 2
    have zz := (eq_div_iff (show (4:ℝ)*log 2≠0 by positivity)).mp zs
    nlinarith only [mul_le_mul_of_nonneg_right zm a.le,zz]
  have nx : ⌊X⌋₊≤2^(4*m^2) := by
    exact_mod_cast (Nat.floor_le (zero_le_one.trans hx)).trans hxpow
  have four : (4:ℝ)^m≤4*exp (sqrt (log 2*log X)) := by
    rw [←ident,← exp_log (by norm_num : (0:ℝ)<4)]
    have powid : (Real.exp (log 4))^m=exp (m*log 4) := (exp_nat_mul _ _).symm
    rw [powid,←exp_add]
    apply exp_le_exp.mpr
    have lf : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num, log_pow];norm_num
    rw [lf]
    nlinarith only [mul_le_mul_of_nonneg_right mc.le a.le]
  refine ⟨by exact_mod_cast card_le_card (prime_subset _),?_⟩
  calc
    _ ≤ 8*(4:ℝ)^m := by exact_mod_cast finite_count nx
    _ ≤ _ := by linarith only [four]

theorem original_type : (type_of% Goormaghtigh.goormaghtigh_conjecture) ↔
    ∀ N : ℕ, IsGoormaghtighNumber N → N=31 ∨ N=8191 := Iff.rfl

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.original_prime_count
#print axioms Goormaghtigh.OddLength.original_type
