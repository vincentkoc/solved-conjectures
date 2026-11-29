import Erdos478AccidentalQuotientCollisions

/-! # Positive rising products and the comparison of unequal strides -/
namespace Erdos478.RisingOverlaps

def rise (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => rise x n*(x+n)

theorem rise_pos {x : ℚ} (hx : 0<x) (n : ℕ) : 0<rise x n := by
  induction n with
  | zero => simp [rise]
  | succ n ih => exact mul_pos ih (by positivity)

theorem rise_mono {x y : ℚ} (hx : 0<x) (xy : x≤y) (n : ℕ) : rise x n≤rise y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact mul_le_mul ih (by linarith : x+n≤y+n) (by positivity) (rise_pos (hx.trans_le xy) n).le

theorem rise_strict {x y : ℚ} (hx : 0<x) (xy : x<y) {n : ℕ} (hn : 0<n) : rise x n<rise y n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (rise_mono hx xy.le k)
    (by linarith : x+k<y+k) (by positivity) (rise_pos (hx.trans xy) k)

theorem rise_add (x : ℚ) (m n : ℕ) : rise x (m+n)=rise x m*rise (x+m) n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    change rise x (m+n)*(x+(↑(m+n : ℕ) : ℚ))=rise x m*(rise (x+m) n*((x+m)+n))
    rw [ih,Nat.cast_add]
    ring

theorem rise_gt_one {x : ℚ} (hx : 1<x) {n : ℕ} (hn : 0<n) : 1<rise x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lower : 1≤rise x n := by
      by_cases h : n=0
      · simp [h,rise]
      · exact (ih (by omega)).le
    have gt : 1<x+n := by linarith [Nat.cast_nonneg (α:=ℚ) n]
    change 1<rise x n*(x+n)
    nlinarith [mul_nonneg (sub_nonneg.mpr lower) (show 0≤x+n by positivity)]

/-- Longer stride at a weakly later start already gives the larger product.
The extra factors start strictly above one even when the first factor is below one. -/
theorem longer_later {x y : ℚ} (hy : 0<y) (yx : y≤x) {a b : ℕ} (hb : 0<b) (ba : b<a) :
    rise y b<rise x a := by
  have h : a=b+(a-b) := by omega
  conv_rhs => rw [h,rise_add]
  apply (rise_mono hy yx b).trans_lt
  have B : (1:ℚ)≤b := by exact_mod_cast hb
  have start : 1<x+b := by linarith
  exact lt_mul_of_one_lt_right (rise_pos (hy.trans_le yx) b) (rise_gt_one start (by omega))

/-- For a common initial number of factors, shifting the earlier start farther
makes its product ratio at least as large. -/
theorem relative_growth {x y : ℚ} (hx : 0<x) (xy : x≤y) {A B : ℚ} (hb : 0≤B) (ba : B≤A) (n : ℕ) :
    rise (y+B) n / rise y n ≤ rise (x+A) n / rise x n := by
  have hy := hx.trans_le xy
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    have compare : (y+B+n)/(y+n)≤(x+A+n)/(x+n) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ba) (show 0≤y+n by positivity),
        mul_nonneg hb (sub_nonneg.mpr xy)]
    simp only [rise,mul_div_mul_comm]
    exact mul_le_mul ih compare (by positivity) (by positivity [rise_pos (by linarith : 0<x+A) n,rise_pos hx n])

#print axioms longer_later
#print axioms relative_growth
end Erdos478.RisingOverlaps
