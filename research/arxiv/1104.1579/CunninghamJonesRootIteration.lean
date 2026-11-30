import Mathlib

/-! Polynomial approximants to the dyadic fixed point for a Jones rational root. -/
namespace CunninghamChain.JonesRootLifts
open Polynomial Finset Real

noncomputable def iteratePoly (j : ℕ) : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => 1 + X * (3*(iteratePoly j n)^(j+1))

theorem constant_one (j n : ℕ) : (iteratePoly j n).coeff 0=1 := by
  cases n <;> simp [iteratePoly]

private theorem power_keeps_coeff (p : ℕ[X]) (h : p.coeff 0=1) (i j : ℕ) :
    p.coeff i ≤ (p^(j+1)).coeff i := by
  rw [pow_succ,coeff_mul]
  have a := single_le_sum (f:=fun u : ℕ×ℕ => (p^j).coeff u.1 * p.coeff u.2)
    (fun _ _ => Nat.zero_le _) (show (0,i)∈antidiagonal i by simp)
  have h0 : (p^j).coeff 0=1 := by
    change constantCoeff (p^j)=1
    rw [map_pow,show constantCoeff p=1 from h,one_pow]
  simpa only [h0,one_mul] using a

theorem top_digit_positive (j n : ℕ) : 0<(iteratePoly j n).coeff n := by
  induction n with
  | zero => simp [iteratePoly]
  | succ n ih =>
    simp only [iteratePoly,coeff_add,coeff_one,Nat.succ_ne_zero,if_false,zero_add,coeff_X_mul,coeff_ofNat_mul]
    have h := power_keeps_coeff (iteratePoly j n) (constant_one j n) n j
    omega

def scale (j : ℕ) := 12*(j+1)

private theorem power_control (d : ℕ) (pos : 0<d) :
    (1+1/(d:ℝ))^d ≤ 3 := by
  have dp : (0:ℝ)<d := by exact_mod_cast pos
  calc
    _ ≤ (exp (1/(d:ℝ)))^d := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using add_one_le_exp (1/(d:ℝ))
    _ = exp 1 := by rw [←Real.exp_nat_mul];field_simp
    _ ≤ 3 := exp_one_lt_three.le

theorem positive_evaluation (j n : ℕ) :
    (iteratePoly j n).eval₂ (Nat.castRingHom ℝ) (1/scale j) ≤ 1+1/((j:ℝ)+1) := by
  induction n with
  | zero => simp [iteratePoly];positivity
  | succ n ih =>
    let z : ℝ := 1/(scale j:ℝ)
    let v := (iteratePoly j n).eval₂ (Nat.castRingHom ℝ) z
    have zp : 0<z := by dsimp [z,scale];positivity
    have vp : 0≤v := by
      rw [show v=((iteratePoly j n).map (Nat.castRingHom ℝ)).eval z from eval₂_eq_eval_map _]
      rw [eval_eq_sum_range]
      exact sum_nonneg fun i _ => mul_nonneg (by rw [coeff_map];exact Nat.cast_nonneg _) (pow_nonneg zp.le _)
    have up : v^(j+1)≤3 := (pow_le_pow_left₀ vp ih _).trans
      (by simpa only [Nat.cast_add_one] using power_control (j+1) (by omega))
    simp only [iteratePoly,eval₂_add,eval₂_one,eval₂_mul,eval₂_X,eval₂_ofNat,eval₂_pow]
    change 1+z*(3*v^(j+1))≤_
    have sz : z*12=1/((j:ℝ)+1) := by dsimp [z,scale];push_cast;field_simp
    nlinarith only [mul_le_mul_of_nonneg_left up zp.le,sz,zp]

theorem coefficient_bound (j n i : ℕ) :
    (iteratePoly j n).coeff i ≤ 2*(scale j)^i := by
  let p := (iteratePoly j n).map (Nat.castRingHom ℝ)
  let R : ℝ := scale j
  have rp : 0<R := by dsimp [R,scale];positivity
  have z : p.eval (1/R)≤2 := by
    have a := positive_evaluation j n
    rw [eval₂_eq_eval_map] at a
    have h : 1/((j:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    exact a.trans (by linarith)
  have term : p.coeff i*(1/R)^i≤2 := by
    by_cases h : i≤p.natDegree
    · apply le_trans _ z
      rw [eval_eq_sum_range]
      exact single_le_sum (f:=fun k => p.coeff k*(1/R)^k)
        (fun k _ => mul_nonneg (by dsimp [p];rw [coeff_map];exact Nat.cast_nonneg _) (by positivity))
        (mem_range.mpr (Nat.lt_succ_of_le h))
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
  rw [one_div, inv_pow, ←div_eq_mul_inv] at term
  have fin := (div_le_iff₀ (pow_pos rp i)).mp term
  dsimp [p,R] at fin
  rw [coeff_map] at fin
  change ((iteratePoly j n).coeff i : ℝ) ≤ 2*(scale j:ℝ)^i at fin
  exact_mod_cast fin

#print axioms top_digit_positive
#print axioms coefficient_bound
end CunninghamChain.JonesRootLifts
