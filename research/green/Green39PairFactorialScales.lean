import Green39TypicalPairMaximum

/-! # Polynomial moments beaten by the logarithmic pair-count cutoff -/

open Real Filter Topology Green39TypicalPairMaximum

namespace Green39PairFactorialScales

theorem grows (D : ℝ) (dp : 0≤D) :
    ∀ᶠ h : ℕ in atTop, (h:ℝ)^D ≤ ((levels h).factorial:ℝ) := by
  let B := ⌈exp D⌉₊
  have eb : exp D ≤ B := Nat.le_ceil _
  have top : Tendsto (fun h : ℕ => log (h:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (B:ℝ),top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)] with h bh zz hp
  have hpos : 0<(h:ℝ) := by exact_mod_cast hp
  have lo : 8*log (h:ℝ) ≤ ⌈8*log (h:ℝ)⌉₊ := Nat.le_ceil _
  have fit : B≤levels h := by
    exact_mod_cast (show (B:ℝ)≤(levels h:ℕ) by unfold levels;push_cast;linarith only [bh,lo,zz])
  have lg : log (h:ℝ) ≤ ((levels h-B:ℕ):ℝ) := by
    rw [Nat.cast_sub fit]
    unfold levels
    push_cast
    linarith only [bh,lo,zz]
  have pow : B^(levels h-B) ≤ (levels h).factorial := by
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos B)).trans (Nat.factorial_mul_pow_sub_le_factorial fit)
  calc
    (h:ℝ)^D = exp (log h*D) := rpow_def_of_pos hpos D
    _ ≤ exp (((levels h-B:ℕ):ℝ)*D) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right lg dp)
    _ = (exp D)^(levels h-B) := exp_nat_mul _ _
    _ ≤ (B:ℝ)^(levels h-B) := pow_le_pow_left₀ (exp_pos _).le eb _
    _ ≤ _ := by exact_mod_cast pow

#print axioms grows

end Green39PairFactorialScales
