import Green49EntropyVolumeLimits

/-! # Strict separation of the block-weight tails at unequal densities -/

open Real Filter
open scoped Topology

namespace Green49TiltedShellDecay

open Green49EntropyVolumeLimits

noncomputable def tilt (p q : ℝ) := (q/p)*((1-p)/(1-q))

theorem tilt_pos {p q : ℝ} (pp : 0<p) (p1 : p<1) (qp : 0<q) (q1 : q<1) :
    0 < tilt p q := mul_pos (div_pos qp pp) (div_pos (sub_pos.mpr p1) (sub_pos.mpr q1))

theorem tilt_le_one_iff {p q : ℝ} (pp : 0<p) (q1 : q<1) :
    tilt p q ≤ 1 ↔ q ≤ p := by
  unfold tilt
  rw [div_mul_div_comm, div_le_one (mul_pos pp (sub_pos.mpr q1))]
  constructor <;> intro h <;> nlinarith

theorem one_le_tilt_iff {p q : ℝ} (pp : 0<p) (q1 : q<1) :
    1 ≤ tilt p q ↔ p ≤ q := by
  unfold tilt
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos pp (sub_pos.mpr q1))]
  constructor <;> intro h <;> nlinarith

/-- The optimized log-moment exponent is strictly negative away from the density. -/
theorem strict_cost {p q : ℝ} (pp : 0<p) (p1 : p<1) (qp : 0<q) (q1 : q<1)
    (ne : p≠q) : log (1-p+p*tilt p q)-q*log (tilt p q) < 0 := by
  have pz := sub_pos.mpr p1
  have qz := sub_pos.mpr q1
  have eq : 1-p+p*tilt p q = (1-p)/(1-q) := by
    unfold tilt
    field_simp
    ring
  have first := log_lt_sub_one_of_pos (div_pos pp qp) (fun h => ne ((div_eq_one_iff_eq qp.ne').mp h))
  have second := log_le_sub_one_of_pos (div_pos pz qz)
  have zero : q*(p/q-1)+(1-q)*((1-p)/(1-q)-1)=0 := by field_simp; ring
  have weighted := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left first qp)
    (mul_le_mul_of_nonneg_left second qz.le)
  rw [zero] at weighted
  rw [eq, tilt, log_mul (div_pos qp pp).ne' (div_pos pz qz).ne', log_div qp.ne' pp.ne']
  rw [log_div pp.ne' qp.ne'] at weighted
  linarith only [weighted]

/-- Every linear-sized block has exponentially vanishing tails at a different density. -/
theorem decay (R B S : ℕ → ℕ) {p q β : ℝ} (pp : 0<p) (p1 : p<1) (qp : 0<q) (q1 : q<1)
    (ne : p≠q) (bp : 0<β)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p))
    (block : Tendsto (fun n => (B n:ℝ)/n) atTop (𝓝 β))
    (cut : Tendsto (fun n => (S n:ℝ)/n) atTop (𝓝 (β*q))) :
    let v := tilt p q
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*(1-(R n:ℝ)/n+((R n:ℝ)/n)*v)^(B n)/v^(S n))
      atTop (𝓝 0) := by
  let v := tilt p q
  let base (n : ℕ) := 1-(R n:ℝ)/n+((R n:ℝ)/n)*v
  have vp : 0<v := tilt_pos pp p1 qp q1
  have basep : 0<1-p+p*v := add_pos (sub_pos.mpr p1) (mul_pos pp vp)
  have baselim : Tendsto base atTop (𝓝 (1-p+p*v)) := (tendsto_const_nhds.sub radius).add (radius.mul_const v)
  have exp_rate := (log_shell_loss.add (block.mul (baselim.log basep.ne'))).sub (cut.mul_const (log v))
  have neg : 0+β*log (1-p+p*v)-β*q*log v < 0 := by
    have h := mul_neg_of_pos_of_neg bp (strict_cost pp p1 qp q1 ne)
    dsimp [v]
    linarith only [h]
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (tendsto_exp_atBot.comp (top.atTop_mul_neg neg exp_rate)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),baselim.eventually (lt_mem_nhds basep)] with n hn hnbase
  dsimp [Function.comp_def]
  have np : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have form : (n:ℝ)*(log ((n:ℝ)+1)/n+B n/n*log (base n)-S n/n*log v) =
      log ((n:ℝ)+1)+log ((base n)^B n)-log (v^S n) := by rw [log_pow,log_pow]; field_simp
  rw [form, exp_sub, exp_add, exp_log (by positivity), exp_log (pow_pos hnbase _),
    exp_log (pow_pos vp _), Nat.cast_add_one]

end Green49TiltedShellDecay

#print axioms Green49TiltedShellDecay.strict_cost
#print axioms Green49TiltedShellDecay.decay
