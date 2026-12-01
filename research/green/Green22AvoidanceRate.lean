import Green22DyadicBudgets

/-! # The real growth rate of the finite avoiding intervals -/

open Green22DyadicBudgets Green22PaletteExtension Green22AvoidingBlock

namespace Green22AvoidanceRate

def length (r : ℕ) := start (base r) * (base r)^(blockCount r)

theorem real_log_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n ∧
      Real.log n ≤ ((Nat.log 2 n : ℝ)+1) * Real.log 2 := by
  have ha : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hb : (n:ℝ) ≤ 2^(Nat.log 2 n+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have hl := Real.log_le_log (by positivity) ha
  have hu := Real.log_le_log (by positivity) hb
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl hu
  exact ⟨hl,hu⟩

theorem scale_bounds {r : ℕ} (hr : 2^128 ≤ r) :
    Real.log r ≤ 16*(width r:ℝ)*Real.log 2 ∧
    (palette (2*base r):ℝ) ≤ 150*Real.log (Real.log r) ∧ 1 ≤ Real.log (Real.log r) := by
  let L := Nat.log 2 r
  let b := width r
  have hL : 128 ≤ L := Nat.le_log_of_pow_le (by decide) hr
  have hL' : (128:ℝ) ≤ L := by exact_mod_cast hL
  have h := real_log_bounds (n:=r) (by omega)
  have hwidth := (costs r hr).2.2.2
  have hw : (L:ℝ)+1 ≤ 16*b := by exact_mod_cast hwidth
  have hwl : 8*b ≤ L := by dsimp [b,width,L]; omega
  have hwl' : 8*(b:ℝ) ≤ L := by exact_mod_cast hwl
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) L)
  change (L:ℝ)*Real.log 2 ≤ Real.log r ∧ Real.log r ≤ ((L:ℝ)+1)*Real.log 2 at h
  have hlog : 4 ≤ Real.log r := by linarith [h.1]
  have hbig : 1 ≤ Real.log (Real.log r) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ Real.log r by linarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hsmall : (b:ℝ)+1 ≤ Real.log r := by linarith [h.1]
  have hh := Real.log_le_log (by positivity) hsmall
  have hq := (real_log_bounds (n:=b+1) (by omega)).1
  rw [Nat.cast_add,Nat.cast_one] at hq
  have hq' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (b+1)))
  refine ⟨h.2.trans (mul_le_mul_of_nonneg_right hw (by linarith)),?_,hbig⟩
  change (palette (2 * 2^b) : ℝ) ≤ _
  rw [palette_pow]
  push_cast
  linarith

theorem length_lower {r : ℕ} (hr : 2^128 ≤ r) :
    Real.exp ((1/9600:ℝ) * r * Real.log r / Real.log (Real.log r)) ≤ length r := by
  have ha := scale_bounds hr
  have hc := (costs r hr).2.2.1
  let k := blockCount r
  let b := width r
  let P := palette (2*base r)
  have hr' : (r:ℝ) ≤ 4*P*k := by exact_mod_cast hc
  have hl : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (show 1≤r by omega))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbase : (base r)^k ≤ length r := Nat.le_mul_of_pos_left _ (by unfold start; positivity)
  have hpos : 0 < (base r)^k := by unfold base; positivity
  have hlen : (0:ℝ) < length r := by exact_mod_cast hpos.trans_le hbase
  have hraw := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ)<((base r)^k:ℕ))
    (by exact_mod_cast hbase : (((base r)^k:ℕ):ℝ) ≤ length r)
  simp only [base, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hraw
  rw [← Real.exp_log hlen, Real.exp_le_exp]
  apply (div_le_iff₀ (show 0 < Real.log (Real.log r) by linarith [ha.2.2])).2
  have hprod := mul_le_mul hr' ha.1 hl (show (0:ℝ) ≤ 4*P*k by positivity)
  have hP := mul_le_mul_of_nonneg_right ha.2.1 (show (0:ℝ) ≤ 64*k*b*Real.log 2 by positivity)
  have hfin := mul_le_mul_of_nonneg_right hraw (show 0 ≤ Real.log (Real.log r) by linarith [ha.2.2])
  change (P:ℝ)*_ ≤ _ at hP
  change (r:ℝ)*Real.log r ≤ 4*P*k*(16*b*Real.log 2) at hprod
  change (k:ℝ)*((b:ℝ)*Real.log 2)*_ ≤ _ at hfin
  nlinarith only [hP,hprod,hfin]

#print axioms length_lower
end Green22AvoidanceRate
