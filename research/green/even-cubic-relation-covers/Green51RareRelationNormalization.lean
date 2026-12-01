import Mathlib

/-! # normalizing the two counting bounds to a uniform relative error -/

open scoped Pointwise

open scoped Classical

namespace Green51EvenRelationCovers

theorem relative_count (q A n L C : ℕ) (qpos : 2 ≤ q) (npos : 2 ≤ n)
    (hA : A = q*(q-1)) (positive : 0 < L) (few : L ≤ q)
    (hi : C ≤ L*A^(n-1))
    (lo : L*((A-q)*A^(n-2)) ≤ C+L.choose 2*A^(n-2)) :
    |(C:ℝ)*(q:ℝ)^2/((A:ℝ)^n*(L:ℝ))-1| ≤ 3/((q:ℝ)-1) := by
  have qa : q ≤ A := by
    rw [hA]
    exact Nat.le_mul_of_pos_right q (by omega)
  have ap : 0 < (A:ℝ) := by exact_mod_cast (zero_lt_two.trans_le (qpos.trans qa))
  have lp : 0 < (L:ℝ) := by exact_mod_cast positive
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast qpos
  have den : 0 < (q:ℝ)-1 := by linarith
  have qp : (q:ℝ) ≠ 0 := by linarith
  have aq : (A:ℝ) = (q:ℝ)*((q:ℝ)-1) := by
    rw [hA,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  let X := (A:ℝ)^(n-2)
  have xp : 0 < X := pow_pos ap _
  have ex1 : n-1 = n-2+1 := by omega
  have ex2 : n = n-2+2 := by omega
  have big : (C:ℝ) ≤ (L:ℝ)*X*A := by
    dsimp [X]
    exact_mod_cast (show C ≤ L*A^(n-2)*A by simpa only [ex1,pow_succ,mul_assoc] using hi)
  have comb : L.choose 2 ≤ L*q := (Nat.choose_le_pow L 2).trans (by simpa [pow_two] using Nat.mul_le_mul_left L few)
  have lower := lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (A^(n-2)) comb) C)
  have small : (L:ℝ)*(((A:ℝ)-q)*X) ≤ C+((L:ℝ)*q)*X := by
    dsimp [X]
    rw [←Nat.cast_sub qa]
    exact_mod_cast lower
  let den0 := X*(L:ℝ)*((q:ℝ)-1)^2
  have dpos : 0 < den0 := by dsimp [den0]; positivity
  have rewrite_ratio : (C:ℝ)*(q:ℝ)^2/((A:ℝ)^n*(L:ℝ)) = C/den0 := by
    have pow_eq : (A:ℝ)^n = X*(A:ℝ)^2 := by
      conv_lhs => rw [ex2,pow_add]
    rw [pow_eq,aq]
    dsimp [den0]
    field_simp [xp.ne',lp.ne',den.ne',qp]
    <;> ring
  let Z := X*(L:ℝ)
  have zp : 0 ≤ Z := mul_nonneg xp.le lp.le
  have lc : ((q:ℝ)-1)*((q:ℝ)-1-3) ≤ A-2*(q:ℝ) := by rw [aq]; nlinarith
  have uc : (A:ℝ) ≤ ((q:ℝ)-1)*((q:ℝ)-1+3) := by rw [aq]; nlinarith
  have lower' : Z*((q-1)*(q-1-3) : ℝ) ≤ C := calc
    _ ≤ Z*((A:ℝ)-2*q) := mul_le_mul_of_nonneg_left lc zp
    _ ≤ _ := by dsimp [Z]; nlinarith only [small]
  have upper' : (C:ℝ) ≤ Z*((q-1)*(q-1+3) : ℝ) := calc
    _ ≤ Z*A := by simpa only [Z,mul_comm,mul_left_comm,mul_assoc] using big
    _ ≤ _ := mul_le_mul_of_nonneg_left uc zp
  have left := div_le_div_of_nonneg_right lower' dpos.le
  have right := div_le_div_of_nonneg_right upper' dpos.le
  have el : Z*((q-1)*(q-1-3) : ℝ)/den0 = 1-3/((q:ℝ)-1) := by
    dsimp [Z,den0]
    field_simp [xp.ne',lp.ne',den.ne']
  have er : Z*((q-1)*(q-1+3) : ℝ)/den0 = 1+3/((q:ℝ)-1) := by
    dsimp [Z,den0]
    field_simp [xp.ne',lp.ne',den.ne']
  rw [el] at left
  rw [er] at right
  rw [rewrite_ratio,abs_le]
  exact ⟨by linarith only [left], by linarith only [right]⟩

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.relative_count
