import Green39MaximumOffDiagonalSums
import Green39TripleEntropy

/-! # A logarithmic off-diagonal representation bound on every critical slice -/

open Real Filter Topology Green39MaximumOffDiagonalSums Green39SparseSumFibres
open Green39TripleEntropy Green39IndependentSliceProbability
open scoped Classical

namespace Green39TypicalPairMaximum

noncomputable def levels (k : ℕ) : ℕ := 1+⌈8*log k⌉₊

theorem level_cost {k : ℕ} (large : 1 ≤ log (k:ℝ)) :
    (2*levels k:ℕ) ≤ (20*log k:ℝ) := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 8*log (k:ℝ) by linarith)
  unfold levels
  push_cast
  linarith

theorem factorial_large {k : ℕ} (kp : 1 ≤ k) : (k:ℝ)^4 ≤ (levels k).factorial := by
  let h := ⌈8*log (k:ℝ)⌉₊
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have lo : 8*log (k:ℝ) ≤ h := Nat.le_ceil _
  have l2 : (1:ℝ)/2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at e
    linarith only [e]
  have hfac : 2^h ≤ (levels k).factorial := by
    simpa [levels,h] using (Nat.factorial_mul_pow_le_factorial (m:=1) (n:=h))
  have ee : (k:ℝ)^4 = exp (4*log k) := by
    rw [show (4:ℝ)=(4:ℕ) by norm_num,exp_nat_mul,exp_log kk]
  rw [ee]
  calc
    _ ≤ exp ((h:ℝ)*log 2) := exp_le_exp.mpr (by nlinarith only [lo,mul_le_mul_of_nonneg_left l2 (show 0≤(h:ℝ) by positivity)])
    _ = (2:ℝ)^h := by rw [exp_nat_mul,exp_log (by norm_num)]
    _ ≤ _ := by exact_mod_cast hfac

theorem typical :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k →
      chance (fun A : Finset G => ¬sparse A (2*levels k)) k ≤ 1/(k:ℝ) := by
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=20) zero_lt_one (by norm_num) 1),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4:ℕ)] with k lar one four
  intro G _ _ _ eq
  let N := Fintype.card G
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have sz : 20*log (k:ℝ) ≤ k := by simpa only [one_mul,pow_one,exp_log kk] using lar
  have fit : 2*levels k ≤ k := by exact_mod_cast (level_cost one).trans sz
  have h := factorial_tail (G:=G) (j:=levels k) (eq ▸ Nat.sqrt_le_self _) (eq ▸ Nat.sqrt_le' _) fit
  have endpt : (N:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (show N≤(k+1)^2 by simpa [←eq,N] using (Nat.lt_succ_sqrt' N).le)
  have fk : (4:ℝ)≤k := by exact_mod_cast four
  have ff : 0<((levels k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply h.trans
  apply (div_le_div_iff₀ ff kk).mpr
  have bound : ((k:ℝ)+1)^2 ≤ 4*(k:ℝ)^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) fk]
  have four' : 4*(k:ℝ)^3 ≤ (k:ℝ)^4 := by nlinarith only [mul_le_mul_of_nonneg_right fk (show 0≤(k:ℝ)^3 by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (endpt.trans bound) kk.le,four',factorial_large (k:=k) (by omega)]

#print axioms level_cost
#print axioms factorial_large
#print axioms typical

end Green39TypicalPairMaximum
