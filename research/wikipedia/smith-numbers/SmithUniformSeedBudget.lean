import SmithSmallPrimeProducts

/-! Balancing the cutoff and the number of available multiplicative seeds. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

open Real Filter

theorem product_budget {b : ℝ} (hb : 0 < b) (hbt : b < 1) :
    ∀ᶠ L : ℝ in atTop,
      4 * log 10 * ((⌊16*L⌋₊ : ℕ) : ℝ)^⌊b*(L/log L)⌋₊ ≤ exp L := by
  let a := (1+b)/2
  have gap : 0 < a-b := by dsimp [a];linarith
  have left : 0 < 1-a := by dsimp [a];linarith
  filter_upwards [eventually_ge_atTop (64:ℝ),
      tendsto_log_atTop.eventually_ge_atTop (b*log 16/(a-b)),
      eventually_ge_atTop (log (4*log 10)/(1-a))] with L hL hlog hsize
  have lp : 0 < L := by linarith
  have ll : 0 < log L := log_pos (by linarith)
  have M : (⌊16*L⌋₊ : ℝ) ≤ 16*L := Nat.floor_le (by positivity)
  have r : (⌊b*(L/log L)⌋₊ : ℝ) ≤ b*(L/log L) := Nat.floor_le (by positivity)
  have size : (⌊b*(L/log L)⌋₊ : ℝ) * log (16*L) ≤ a*L := by
    apply (mul_le_mul_of_nonneg_right r (log_nonneg (by linarith))).trans
    rw [log_mul (by norm_num) lp.ne']
    have e := (div_le_iff₀ gap).mp hlog
    have h : b*(log 16 + log L) ≤ a*log L := by linarith
    calc
      _ = (b*(log 16 + log L)/log L)*L := by ring
      _ ≤ a*L := mul_le_mul_of_nonneg_right ((div_le_iff₀ ll).mpr h) lp.le
  have cpos : 0 < 4*log 10 := by positivity
  calc
    _ ≤ 4*log 10 * (16*L)^⌊b*(L/log L)⌋₊ := by gcongr
    _ = exp (log (4*log 10) + (⌊b*(L/log L)⌋₊ : ℝ)*log (16*L)) := by
      rw [exp_add,exp_nat_mul,exp_log cpos,exp_log (by positivity)]
    _ ≤ exp L := by apply exp_le_exp.mpr;linarith [(div_le_iff₀ left).mp hsize]

theorem seed_budget {b c : ℝ} (hc : 0 < c) (hcb : c < b*log 2) :
    ∀ᶠ L : ℝ in atTop, ∃ K : ℕ, 18*K+106 ≤ 2^⌊b*(L/log L)⌋₊ ∧
      exp (exp (c*(L/log L))) ≤ (2:ℝ)^K := by
  have gap : 0 < b*log 2-c := by linarith
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have lp : 0 < log 2 := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),
      log_scale_tendsto.eventually_ge_atTop (log 500/(b*log 2-c))] with L hL hlarge
  let u := L/log L
  have hu : 0 ≤ u := div_nonneg (by linarith) (log_nonneg (by linarith))
  let r := ⌊b*u⌋₊
  let K := ⌈exp (c*u)/log 2⌉₊
  have epos : 1 ≤ exp (c*u) := one_le_exp (mul_nonneg hc.le hu)
  have ub : (K:ℝ) ≤ 2*exp (c*u)+1 := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ exp (c*u)/log 2 by positivity)
    have f : exp (c*u)/log 2 ≤ 2*exp (c*u) := by
      rw [div_le_iff₀ lp]
      nlinarith [mul_le_mul_of_nonneg_left h2 (exp_pos (c*u)).le]
    dsimp [K];linarith
  have amp : (500:ℝ) ≤ exp ((b*log 2-c)*u) := by
    rw [← log_le_iff_le_exp (by norm_num)]
    simpa [u,mul_comm] using (div_le_iff₀ gap).mp hlarge
  have floorlt : b*u < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have large : 500*exp (c*u) ≤ 2*(2:ℝ)^r := calc
    _ ≤ exp ((b*log 2-c)*u) * exp (c*u) :=
      mul_le_mul_of_nonneg_right amp (exp_pos _).le
    _ = exp ((b*u)*log 2) := by rw [← exp_add];ring_nf
    _ ≤ exp (((r:ℝ)+1)*log 2) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right floorlt.le lp.le)
    _ = 2*(2:ℝ)^r := by rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by norm_num)];ring
  refine ⟨K,?_,?_⟩
  · change 18*K+106 ≤ 2^r
    have : 18*(K:ℝ)+106 ≤ (2:ℝ)^r := by linarith
    exact_mod_cast this
  · change exp (exp (c*u)) ≤ (2:ℝ)^K
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul]
    apply exp_le_exp.mpr
    exact (div_le_iff₀ lp).mp (Nat.le_ceil _)

#print axioms SmithNumber.MultipleCounts.product_budget
#print axioms SmithNumber.MultipleCounts.seed_budget

end SmithNumber.MultipleCounts
