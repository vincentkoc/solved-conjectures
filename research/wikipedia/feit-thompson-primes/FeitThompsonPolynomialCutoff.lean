import Mathlib

/-! # Choosing a polynomial-size cutoff for the prime-factor certificates -/

open Real Filter
namespace FeitThompsonPrimeConjecture.PrimeRows

noncomputable def cutoff (p N : ℕ) : ℕ := ⌊(N:ℝ)^(1/(16*(p:ℝ)))⌋₊

theorem cutoff_bounds {p : ℕ} (hp : 0<p) :
    ∀ᶠ N : ℕ in atTop, let z := cutoff p N
      1<z ∧ (z^(4*p))^4 ≤ N ∧ 1≤log (z:ℝ) ∧
      log (N:ℝ) ≤ (32*(p:ℝ))*log (z:ℝ) ∧
      ((z:ℝ)+1)*(log N)^2 ≤ 2*N := by
  let d := 16*(p:ℝ)
  let b := 1/d
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have p1 : 1≤(p:ℝ) := by exact_mod_cast hp
  have dp : 0<d := by dsimp [d]; positivity
  have bp : 0<b := one_div_pos.mpr dp
  have bd : b*d=1 := by dsimp [b]; field_simp
  have bh : b≤1/2 := one_div_le_one_div_of_le (by norm_num) (by dsimp [d]; linarith)
  have large := (tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop
  have slow := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [large.eventually_ge_atTop 3,eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually slow] with N big n2 logarithm
  let z := cutoff p N
  have n1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have np : 0<(N:ℝ) := by linarith
  have logn := log_nonneg n1
  have z3 : 3≤z := Nat.le_floor (by exact_mod_cast big : (3:ℝ)≤(N:ℝ)^b)
  have z2 : (2:ℝ)≤z := by exact_mod_cast (show 2≤z by omega)
  have zp : 0<(z:ℝ) := by linarith
  have lo : (z:ℝ)≤(N:ℝ)^b := Nat.floor_le (rpow_nonneg np.le _)
  have hi : (N:ℝ)^b<(z:ℝ)+1 := Nat.lt_floor_add_one _
  have dcast : ((4*p*4:ℕ):ℝ)=d := by dsimp [d]; push_cast; ring
  have lg : 1≤log (z:ℝ) :=
    (show 1≤log (3:ℝ) by linarith only [log_three_gt_d9]).trans
      (log_le_log (by norm_num) (by exact_mod_cast z3))
  refine ⟨by omega,?_,lg,?_,?_⟩
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg z) lo (4*p*4)
    rw [← rpow_mul_natCast np.le,dcast,bd,rpow_one,pow_mul] at h
    exact_mod_cast h
  · have zz : (z:ℝ)+1≤(z:ℝ)^2 := by nlinarith only [z2,mul_nonneg (show 0≤(z:ℝ)-2 by linarith) zp.le]
    have l := log_le_log (rpow_pos_of_pos np _) (hi.le.trans zz)
    rw [log_rpow np, log_pow] at l
    have t := mul_le_mul_of_nonneg_right l dp.le
    change log (N:ℝ) ≤ 32*(p:ℝ)*log (z:ℝ)
    calc
      _ = (b*log (N:ℝ))*d := by rw [mul_right_comm,bd,one_mul]
      _ ≤ _ := by dsimp [d] at t; linarith only [t]
  · have grow : (log N)^2 ≤ (N:ℝ)^((1:ℝ)/2) := by
      simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log (N:ℝ))),abs_of_nonneg (rpow_nonneg np.le _)] using logarithm
    have root := one_le_rpow n1 (by norm_num : (0:ℝ)≤1/2)
    have small := lo.trans (rpow_le_rpow_of_exponent_le n1 bh)
    have zbound : (z:ℝ)+1≤2*(N:ℝ)^((1:ℝ)/2) := by linarith
    have prod := mul_le_mul zbound grow (sq_nonneg _) (by positivity)
    calc _ ≤ _ := prod
         _ = _ := by rw [mul_assoc,←rpow_add np]; norm_num

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.cutoff_bounds
