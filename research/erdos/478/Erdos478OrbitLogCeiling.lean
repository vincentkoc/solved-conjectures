import Erdos478OrbitDeficitCeiling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A discrete upper bound for the product of the orders of the signed permutation groups. -/
namespace Erdos478.ReflectedOrbit
open Real Finset
noncomputable section

private theorem log_step {x : ℝ} (pos : 0<x) : 1≤(x+1)*(log (x+1)-log x) := by
  have xp : 0<x+1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos pos xp)
  rw [log_div pos.ne' xp.ne'] at h
  have mul := mul_le_mul_of_nonneg_left h xp.le
  have eq : (x+1)*(x/(x+1)-1) = -1 := by field_simp; ring
  rw [eq] at mul
  linarith

private theorem log_fact (n : ℕ) :
    log (n.factorial:ℝ) ≤ ((n:ℝ)+1)*log (n+1)-n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    have step := log_step (x:=(n:ℝ)+1) (by positivity)
    linarith

theorem orbitDegree_succ (n : ℕ) :
    orbitDegree (n+1)=orbitDegree n * (2^(n+1)*(n+1).factorial) := by
  unfold orbitDegree
  rw [Fin.prod_univ_castSucc]
  rfl

theorem log_orbit_upper (n : ℕ) :
    4*log (orbitDegree n:ℝ) ≤ 2*n*(n+1)*log 2 +
      2*(n+1)*(n+2)*log (n+2)-3*n*(n+1) := by
  induction n with
  | zero =>
    simp only [orbitDegree,Finset.univ_eq_empty,Finset.prod_empty,Nat.cast_one,log_one,Nat.cast_zero]
    simp only [zero_add,zero_mul,mul_zero,sub_zero]
    nlinarith only [log_nonneg (by norm_num : (1:ℝ)≤2)]
  | succ n ih =>
    rw [orbitDegree_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by exact_mod_cast (orbitDegree_pos n).ne') (by positivity),
      log_mul (by positivity) (by positivity),log_pow,Nat.cast_succ]
    have fac := log_fact (n+1)
    rw [Nat.cast_succ] at fac
    have step := log_step (x:=(n:ℝ)+2) (by positivity)
    have scaled := mul_le_mul_of_nonneg_left step (by positivity : 0≤2*((n:ℝ)+2))
    ring_nf at ih fac scaled ⊢
    linarith

#print axioms log_orbit_upper
#print axioms orbitDegree_succ
end
end Erdos478.ReflectedOrbit