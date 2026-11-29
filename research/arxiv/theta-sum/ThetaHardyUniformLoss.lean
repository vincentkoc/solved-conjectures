import ThetaHardyDegreeSpacing

/-! Uniform binomial loss bounds of order r whenever at least r moments are sampled. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaHardyUniformLoss
open ThetaHardyBinomialWeights ThetaHardyDegreeSpacing

def factor (r : ℕ) : ℝ := 1+log r/log 2

lemma factor_pos {r : ℕ} (hr : 0<r) : 0<factor r := by
  have n := div_nonneg (log_nonneg (show (1:ℝ)≤r by exact_mod_cast hr)) (log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold factor;linarith

lemma log_pos_at {k : ℕ} (hk : 0<k) : 0<log ((k:ℝ)+1) :=
  log_pos (by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])

lemma first {k n : ℕ} (hk : 0<k) (hn : 0<n) {d : ℝ} (hd : 0<d) :
    loss d n^k≤4*spacing k d*log n := by
  by_cases h : 2*spacing k d*log n≤1
  · exact layer hk hn hd h
  have B := pow_le_one₀ (loss_bounds hd.le hn).1 (loss_bounds hd.le hn).2 (n:=k)
  linarith only [B,lt_of_not_ge h]

lemma group {r k : ℕ} (hr : 0<r) (hk : r≤k) {d : ℝ} (hd : 0<d) :
    spacing (k/r) d≤factor r*spacing k d := by
  let m := k/r
  have hm : 0< m := Nat.div_pos hk hr
  have rp : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have mp : 0<(m:ℝ)+1 := by positivity
  have lm := log_pos_at hm
  have lk := log_pos_at (hr.trans_le hk)
  have two := log_pos (by norm_num : (1:ℝ)<2)
  have lr := log_nonneg (show (1:ℝ)≤r by exact_mod_cast hr)
  have a : k+1≤r*(m+1) := by
    have t := Nat.mod_add_div k r
    have u := Nat.mod_lt k hr
    change k+1≤r*(k/r+1)
    rw [Nat.mul_succ];omega
  have t := log_le_log (by positivity : (0:ℝ)<(k:ℝ)+1) (show (k:ℝ)+1≤r*((m:ℝ)+1) by exact_mod_cast a)
  rw [log_mul rp.ne' mp.ne'] at t
  have m2 : log 2≤log ((m:ℝ)+1) := log_le_log (by norm_num) (by exact_mod_cast (by omega : 2≤ m+1))
  have B := mul_le_mul_of_nonneg_left m2 (div_nonneg lr two.le)
  rw [div_mul_cancel₀ _ two.ne'] at B
  have cmp : log ((k:ℝ)+1)/log ((m:ℝ)+1)≤factor r := by
    rw [div_le_iff₀ lm,factor,add_mul,one_mul];linarith only [t,B]
  change d/log ((m:ℝ)+1)≤factor r*(d/log ((k:ℝ)+1))
  calc _ = d/log ((k:ℝ)+1)*(log ((k:ℝ)+1)/log ((m:ℝ)+1)) := by field_simp
       _ ≤ _ := (mul_le_mul_of_nonneg_left cmp (div_nonneg hd.le lk.le)).trans_eq (mul_comm ..)

theorem order {r k n : ℕ} (hr : 0<r) (hk : r≤k) (hn : 0<n) {d : ℝ} (hd : 0<d) :
    loss d n^k≤(4*factor r*spacing k d*log n)^r := by
  have hm := Nat.div_pos hk hr
  have L := first hm hn hd
  have B := group hr hk hd
  have C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤4))
    (log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn))
  have cmp : loss d n^(k/r)≤4*factor r*spacing k d*log n := by linarith only [L,C]
  apply (pow_le_pow_of_le_one (loss_bounds hd.le hn).1 (loss_bounds hd.le hn).2 (Nat.div_mul_le_self k r)).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (loss_bounds hd.le hn).1 _) cmp _

#print axioms group
#print axioms order
end Arxiv.«2501.03234».ThetaHardyUniformLoss
