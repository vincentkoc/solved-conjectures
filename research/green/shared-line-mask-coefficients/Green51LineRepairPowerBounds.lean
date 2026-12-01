import Green51MaskedLiftScaleBudgets

/-! # Power savings for repairing arbitrary sparse omitting sets -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51SharedLines

private theorem linear_budget (c R : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,((128*(c+2*m+1)*(R+1)^3 : ℕ) : ℝ) ≤ (2 : ℝ)^(δ*m) := by
  let C : ℕ := 128*(c+3)*(R+1)^3
  let b : ℝ := 2^δ
  have cp : 0 < (C : ℝ) := by dsimp [C];positivity
  have bp : 1 < b := Real.one_lt_rpow (by norm_num) pos
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 1 bp).eventually
    (gt_mem_nhds (one_div_pos.mpr cp))
  filter_upwards [ev,eventually_ge_atTop 1] with m sm pm
  change (m : ℝ)^1/b^m < 1/C at sm
  rw [pow_one,div_lt_div_iff₀ (pow_pos (by linarith : 0 < b) _) cp,one_mul] at sm
  have bound : c+2*m+1 ≤ (c+3)*m := by
    have a := Nat.le_mul_of_pos_right c pm
    nlinarith only [a,pm]
  have natBound : 128*(c+2*m+1)*(R+1)^3 ≤ C*m := by
    calc _ ≤ 128*((c+3)*m)*(R+1)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
         _ = C*m := by dsimp [C];ring
  have cast : ((128*(c+2*m+1)*(R+1)^3 : ℕ) : ℝ) ≤ (C : ℝ)*m := by exact_mod_cast natBound
  apply cast.trans
  rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
  simpa [b,mul_comm] using sm.le

theorem three_eighths_budget (c R : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,7 ≤ m/4 ∧ ∀ d : ℕ,
      (d : ℝ) ≤ ((2 : ℝ)^(c+2*m))^(3/8-ε) →
      128*(c+2*m+1)*(R+1)^3 ≤ 2^(m/4) ∧
        128*(c+2*m+1)*(R+1)^3*d ≤ (2^(m/4))^3 := by
  let δ := min ε (1/16)
  have dp : 0 < δ := lt_min pos (by norm_num)
  obtain ⟨M,bM⟩ := exists_nat_gt (((c : ℝ)+5)/ε)
  filter_upwards [linear_budget c R dp,eventually_ge_atTop M,eventually_ge_atTop 28] with m cost late pm
  let b := m/4
  have rm : (m : ℝ) ≤ 4*(b : ℝ)+3 := by exact_mod_cast (show m ≤ 4*b+3 by dsimp [b];omega)
  have mpos : 28 ≤ (m : ℝ) := by exact_mod_cast pm
  have be : 7 ≤ b := by dsimp [b];omega
  have cm : (c : ℝ)+5 ≤ (m : ℝ)*ε :=
    ((div_lt_iff₀ pos).mp bM).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast late) pos.le)
  have ds : δ*m ≤ (1/16 : ℝ)*m :=
    mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
  have de : δ*m ≤ ε*m :=
    mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  refine ⟨be,fun d hd => ⟨?_,?_⟩⟩
  · have lim := cost.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith : δ*m ≤ b))
    rw [Real.rpow_natCast] at lim
    exact_mod_cast lim
  · have label : ((2 : ℝ)^(c+2*m))^(3/8-ε) = (2 : ℝ)^(((c+2*m : ℕ):ℝ)*(3/8-ε)) := by
      rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
    rw [label] at hd
    have exponent : δ*m+((c+2*m : ℕ):ℝ)*(3/8-ε) ≤ (b : ℝ)*3 := by
      push_cast
      nlinarith only [de,cm,rm,mul_nonneg (Nat.cast_nonneg c) pos.le,Nat.cast_nonneg (α := ℝ) c]
    have lim := (mul_le_mul cost hd (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le)
    rw [←Real.rpow_add (by norm_num)] at lim
    have lim2 := lim.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent)
    have cube : (2:ℝ)^((b:ℝ)*3)=((2:ℝ)^b)^3 := by
      simpa only [Nat.cast_ofNat,Real.rpow_natCast] using
        (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (b:ℝ) 3)
    rw [cube] at lim2
    exact_mod_cast lim2

end Green51SharedLines

#print axioms Green51SharedLines.three_eighths_budget
