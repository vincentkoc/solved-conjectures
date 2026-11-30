import Green39UnrestrictedCoverBound

/-! # Entropy and the fixed-template tail at the triple-set threshold -/

open Real Filter Topology

namespace Green39TripleEntropy

theorem polynomial_domination {b C : ℝ} (bp : 0 < b) (cp : 0 < C) (j : ℕ) :
    ∀ᶠ z : ℝ in atTop, C*z^j ≤ exp (b*z) := by
  have decay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) b bp
  simp only [rpow_natCast] at decay
  filter_upwards [decay.eventually_lt_const (one_div_pos.mpr cp)] with z hz
  rw [neg_mul,exp_neg,←div_eq_mul_inv] at hz
  have cross := (div_lt_div_iff₀ (exp_pos _) cp).mp hz
  linarith only [cross]

theorem penalty {N k m z a : ℝ} (kp : 0<k) (mp : 0 < m) (zp : 0<z)
    (size : k^2 ≤ N) (budget : m ≤ k*z) (room : 0 < N-k-m)
    (ratio : k*m ≤ (a*z)*(N-k-m)) (ek : exp z=k) :
    exp ((1-2*a)*z)/(2*z^2) ≤ (N*exp (-(k*m)/(N-k-m)))^2/(2*k*m^2) := by
  have np := (sq_pos_of_pos kp).trans_le size
  have rat := (div_le_iff₀ room).mpr ratio
  have rate : exp (-a*z) ≤ exp (-(k*m)/(N-k-m)) := by
    apply exp_le_exp.mpr
    rw [neg_div];linarith only [rat]
  have mu : k^2*exp (-a*z) ≤ N*exp (-(k*m)/(N-k-m)) :=
    mul_le_mul size rate (exp_pos _).le np.le
  have den : 2*k*m^2 ≤ 2*k*(k*z)^2 := by gcongr
  have ident : exp ((1-2*a)*z)/(2*z^2) =
      (k^2*exp (-a*z))^2/(2*k*(k*z)^2) := by
    have ee : exp ((1-2*a)*z)=k*(exp (-a*z))^2 := by
      rw [←ek,←exp_nat_mul,←exp_add]
      congr 1
      push_cast
      ring
    rw [ee]
    field_simp
  rw [ident]
  apply (div_le_div_of_nonneg_right (by gcongr : (k^2*exp (-a*z))^2 ≤ (N*exp (-(k*m)/(N-k-m)))^2) (by positivity)).trans
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) den

theorem ratio_room {N k m z a β : ℝ} (kp : 0<k) (zz : 1≤z)
    (bp : 0<β) (ab : β<a) (bo : β≤1) (size : k^2≤N) (budget : m≤β*k*z)
    (lar : (4*a/(a-β))*z ≤ k) :
    0 < N-k-m ∧ k*m ≤ (a*z)*(N-k-m) := by
  have ap := bp.trans ab
  have gap : 0 < a-β := sub_pos.mpr ab
  have cross : 4*a*z ≤ k*(a-β) := by
    apply (div_le_iff₀ gap).mp
    simpa only [div_mul_eq_mul_div] using lar
  have mz : m ≤ k*z := budget.trans (by nlinarith only [mul_le_mul_of_nonneg_right bo (mul_nonneg kp.le (zero_le_one.trans zz))])
  have small : a*(k+m) ≤ (a-β)*k^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left mz ap.le,mul_le_mul_of_nonneg_left cross kp.le,
      mul_le_mul_of_nonneg_left zz (mul_nonneg ap.le kp.le),mul_nonneg (mul_nonneg ap.le kp.le) (zero_le_one.trans zz)]
  have mass : β*N ≤ a*(N-k-m) := by
    nlinarith only [small,mul_le_mul_of_nonneg_left size gap.le]
  have np := (sq_pos_of_pos kp).trans_le size
  have dp : 0<N-k-m := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos bp np) mass) ap.le
  refine ⟨dp,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left budget kp.le,
    mul_le_mul_of_nonneg_right size (mul_nonneg bp.le (zero_le_one.trans zz)),
    mul_le_mul_of_nonneg_right mass (zero_le_one.trans zz)]

theorem entropy_gap {a z : ℝ} (zp : 1≤z)
    (dom : 70*z^4 ≤ exp ((1/2-2*a)*z)) :
    32*exp (z/2)*z^2 - exp ((1-2*a)*z)/(2*z^2) ≤ -z := by
  have zz := zero_lt_one.trans_le zp
  have split : exp ((1-2*a)*z) = exp (z/2)*exp ((1/2-2*a)*z) := by
    rw [←exp_add];congr 1;ring
  have ee : 1 ≤ exp (z/2) := one_le_exp (by positivity)
  have bound : 35*exp (z/2)*z^2 ≤ exp ((1-2*a)*z)/(2*z^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_left dom (exp_pos (z/2)).le]
  have z2 : z ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr zp) zz.le]
  nlinarith only [bound,z2,mul_le_mul_of_nonneg_right ee (sq_nonneg z),zz.le]

#print axioms polynomial_domination
#print axioms penalty
#print axioms ratio_room
#print axioms entropy_gap

end Green39TripleEntropy
