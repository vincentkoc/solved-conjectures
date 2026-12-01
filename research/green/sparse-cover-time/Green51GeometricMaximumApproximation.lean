import Green51SparseCoverTimeEnvelopes

/-! # An exponential comparison for independent geometric waiting times -/

open scoped Pointwise

open Filter Green51SparseOrbitCounts
open scoped Topology

namespace Green51SparseCoverTime

noncomputable def independentChance (M n : ℕ) : ℝ := (1-rate n)^M

theorem unit_rate (n : ℕ) : 0 < rate n ∧ rate n ≤ 1 := by
  unfold rate
  exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num)⟩

theorem single_error {a : ℝ} (nn : 0 ≤ a) :
    |1-a-Real.exp (-a)| ≤ a^2 := by
  have el := Real.one_sub_le_exp_neg a
  have inv : Real.exp (-a) ≤ 1/(1+a) := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp a])
  rw [abs_of_nonpos (by linarith)]
  have le : 1/(1+a) ≤ 1-a+a^2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (sq_nonneg a) nn]
  linarith

theorem powers_error {a : ℝ} (nn : 0 ≤ a) (au : a ≤ 1) (M : ℕ) :
    |(1-a)^M - Real.exp (-(M*a))| ≤ a^2*M*Real.exp (-((M-1:ℕ)*a)) := by
  have h := abs_pow_sub_pow_le (1-a) (Real.exp (-a)) M
  have n0 : 0 ≤ 1-a := by linarith
  rw [abs_of_nonneg n0,abs_of_pos (Real.exp_pos _),max_eq_right (Real.one_sub_le_exp_neg a)] at h
  simp only [←Real.exp_nat_mul,mul_neg] at h
  refine h.trans ?_
  gcongr
  exact single_error nn

theorem uniform_power_error {a : ℝ} (nn : 0 ≤ a) (au : a ≤ 1) {M : ℕ} (large : 2 ≤ M) :
    |(1-a)^M-Real.exp (-(M*a))| ≤ 8/M := by
  have h := powers_error nn au M
  have r : (2:ℝ) ≤ M := by exact_mod_cast large
  have fac : -(((M-1:ℕ):ℝ)*a) ≤ -(M*a/2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr r) nn]
  have bd := Real.pow_div_factorial_le_exp ((M:ℝ)*a/2) (by positivity) 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.reduceMul, Nat.cast_one] at bd
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr fac) (by positivity)).trans ?_)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (M:ℝ))]
  nlinarith

theorem independent_bounds (M n : ℕ) :
    let a := rate n
    1-M*a ≤ independentChance M n ∧ independentChance M n*(1+M*a) ≤ 1 := by
  obtain ⟨ap,au⟩ := unit_rate n
  have p : 0 ≤ 1-rate n := by linarith
  constructor
  · simpa only [independentChance,mul_neg,←sub_eq_add_neg] using
      one_add_mul_le_pow (by linarith : -2 ≤ -(rate n)) M
  · have h := pow_le_pow_left₀ p (Real.one_sub_le_exp_neg (rate n)) M
    rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg] at h
    change (1-rate n)^M*(1+(M:ℝ)*rate n) ≤ 1
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [inv_mul_eq_div,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((M:ℝ)*rate n)]

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.independentChance
#print axioms Green51SparseCoverTime.unit_rate
#print axioms Green51SparseCoverTime.single_error
#print axioms Green51SparseCoverTime.powers_error
#print axioms Green51SparseCoverTime.uniform_power_error
#print axioms Green51SparseCoverTime.independent_bounds
