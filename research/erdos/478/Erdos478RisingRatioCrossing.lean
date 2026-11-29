import Erdos478UnequalRisingStrides

/-! # The ratio of consecutive unequal-stride chunks crosses one at most once -/
namespace Erdos478.RisingOverlaps

theorem longer_growth {x y : ℚ} (hx : 0<x) (xy : x≤y) {a b : ℕ} (ba : b<a) :
    rise (y+b) b/rise y b < rise (x+a) a/rise x a := by
  have aa : 0<(a:ℚ) := by exact_mod_cast (show 0<a by omega)
  have h := relative_growth hx xy (Nat.cast_nonneg (α:=ℚ) b) (show (b:ℚ)≤a by exact_mod_cast ba.le) b
  have extra : 1<rise ((x+a)+b) (a-b)/rise (x+b) (a-b) := by
    apply (one_lt_div (rise_pos (by positivity) _)).mpr
    apply rise_strict (by positivity) (by linarith) (by omega)
  calc
    _ ≤ rise (x+a) b/rise x b := h
    _ < (rise (x+a) b/rise x b)*(rise ((x+a)+b) (a-b)/rise (x+b) (a-b)) :=
      lt_mul_of_one_lt_right (div_pos (rise_pos (by positivity) _) (rise_pos hx _)) extra
    _ = _ := by
      conv_rhs =>
        rw [show rise (x+a) a=rise (x+a) b*rise (x+a+b) (a-b) by
          rw [←rise_add, Nat.add_sub_of_le ba.le]]
        rw [show rise x a=rise x b*rise (x+b) (a-b) by
          rw [←rise_add, Nat.add_sub_of_le ba.le]]
      rw [mul_div_mul_comm]

def ratio (a b : ℕ) (x y : ℚ) (n : ℕ) :=
  rise (x+n*a) a / rise (y+n*b) b

theorem ratio_pos {a b n : ℕ} {x y : ℚ} (hx : 0<x) (hy : 0<y) :
    0<ratio a b x y n := div_pos (rise_pos (by positivity) _) (rise_pos (by positivity) _)

/-- Once a chunk ratio reaches one it is strictly above one at every later chunk. -/
theorem next_above {a b : ℕ} (hb : 0<b) (ba : b<a) {x y : ℚ} (hx : 0<x) (hy : 0<y)
    (n : ℕ) (now : 1≤ratio a b x y n) : 1<ratio a b x y (n+1) := by
  let X : ℚ := x+n*a
  let Y : ℚ := y+n*b
  have Xp : 0<X := by dsimp [X];positivity
  have Yp : 0<Y := by dsimp [Y];positivity
  have next : ratio a b x y (n+1)=rise (X+a) a/rise (Y+b) b := by
    simp [ratio,X,Y,add_mul,add_assoc]
  rw [next]
  by_cases h : X≤Y
  · apply now.trans_lt
    apply (div_lt_div_iff₀ (rise_pos Yp _) (rise_pos (by positivity) _)).mpr
    have grows := (div_lt_div_iff₀ (rise_pos Yp b) (rise_pos Xp a)).mp (longer_growth Xp h ba)
    change rise X a*rise (Y+b) b<rise (X+a) a*rise Y b
    rw [mul_comm (rise X a)]
    exact grows
  · apply (one_lt_div (rise_pos (by positivity) _)).mpr
    have h' : (b:ℚ)≤a := by exact_mod_cast ba.le
    exact longer_later (by positivity) (add_le_add (le_of_not_ge h) h') hb ba

theorem later_above {a b : ℕ} (hb : 0<b) (ba : b<a) {x y : ℚ} (hx : 0<x) (hy : 0<y)
    {i j : ℕ} (ij : i<j) (now : 1≤ratio a b x y i) : 1<ratio a b x y j := by
  induction j,ij using Nat.le_induction with
  | base => exact next_above hb ba hx hy i now
  | succ j _ ih => exact next_above hb ba hx hy j ih.le

#print axioms longer_growth
#print axioms next_above
#print axioms later_above
end Erdos478.RisingOverlaps
