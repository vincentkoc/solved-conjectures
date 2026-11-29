import Green33CoreSquareCenters
import Mathlib
/-! On one side of its center, a quadratic annulus over a translated interval
contains integer arguments in a window of square-root width. -/
namespace Green33UniformSizeWindows
noncomputable def center (T U:ℂ) (z:ℤ):ℝ := (‖(z:ℂ)-U‖/‖T‖)^2

private theorem real_gap (a b:ℝ) (same:0 ≤ a*b) : (a-b)^2 ≤ |a^2-b^2| := by
  have h:=mul_nonneg same (sq_nonneg (a-b))
  have sq:(a^2-b^2)^2-((a-b)^2)^2=4*(a*b)*(a-b)^2:=by ring
  have n:0 ≤ |a^2-b^2|:=abs_nonneg _
  have e:|a^2-b^2|^2=(a^2-b^2)^2:=sq_abs _
  nlinarith only [h,sq,e,n,sq_nonneg (a-b)]

theorem axis_square (U:ℂ) (z:ℤ):‖(z:ℂ)-U‖^2=((z:ℝ)-U.re)^2+U.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];simp;ring

theorem quadratic_width {T U:ℂ} (nz:T≠0) (z y:ℤ)
    (side:0 ≤ ((z:ℝ)-U.re)*((y:ℝ)-U.re)) :
    ((z:ℝ)-y)^2 ≤ ‖T‖^2*|center T U z-center T U y| := by
  have raw:=real_gap _ _ side
  rw [show (z:ℝ)-U.re-((y:ℝ)-U.re)=(z:ℝ)-y by ring] at raw
  have diff:‖T‖^2*(center T U z-center T U y)=((z:ℝ)-U.re)^2-((y:ℝ)-U.re)^2 := by
    simp only [center,div_pow,axis_square]
    field_simp [norm_ne_zero_iff.mpr nz];ring
  rw [←diff,abs_mul,abs_of_nonneg (sq_nonneg _)] at raw
  exact raw
theorem center_interval {T U:ℂ} (z y e:ℤ) (b V i j:ℕ)
    (iz:i<V) (jz:j<V) (ip:0<b+i) (jp:0<b+j)
    (readi:(⌊center T U z⌋+e).toNat=b+i) (readj:(⌊center T U y⌋+e).toNat=b+j) :
    |center T U z-center T U y| ≤ (V:ℝ)+1 := by
  let x:=center T U z
  let w:=center T U y
  have ia:⌊x⌋+e=(b:ℤ)+i:=by change (⌊x⌋+e).toNat=b+i at readi;omega
  have ib:⌊w⌋+e=(b:ℤ)+j:=by change (⌊w⌋+e).toNat=b+j at readj;omega
  have diff:((⌊x⌋:ℤ):ℝ)-((⌊w⌋:ℤ):ℝ)=(i:ℝ)-j:=by
    exact_mod_cast (show ⌊x⌋-⌊w⌋=(i:ℤ)-j by omega)
  have il:(i:ℝ) ≤ V:=by exact_mod_cast iz.le
  have jl:(j:ℝ) ≤ V:=by exact_mod_cast jz.le
  have window:|x-w| ≤ (V:ℝ)+1:=abs_le.mpr ⟨by linarith only [diff,Int.floor_le x,Int.lt_floor_add_one w,jl,Nat.cast_nonneg (α:=ℝ) i],
    by linarith only [diff,Int.floor_le w,Int.lt_floor_add_one x,il,Nat.cast_nonneg (α:=ℝ) j]⟩
  exact window

theorem translated_pair {T U:ℂ} (nz:T≠0) (z y e:ℤ) (b V i j:ℕ)
    (iz:i<V) (jz:j<V) (ip:0<b+i) (jp:0<b+j)
    (readi:(⌊center T U z⌋+e).toNat=b+i) (readj:(⌊center T U y⌋+e).toNat=b+j)
    (side:0 ≤ ((z:ℝ)-U.re)*((y:ℝ)-U.re)) :
    |z-y| ≤ (⌈‖T‖*Real.sqrt ((V:ℝ)+1)⌉₊:ℤ) := by
  have window:=center_interval z y e b V i j iz jz ip jp readi readj
  have width:((z:ℝ)-y)^2 ≤ ‖T‖^2*((V:ℝ)+1):=(quadratic_width nz z y side).trans
    (mul_le_mul_of_nonneg_left window (sq_nonneg _))
  have sq:(‖T‖*Real.sqrt ((V:ℝ)+1))^2=‖T‖^2*((V:ℝ)+1):=by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have bd:|(z:ℝ)-y| ≤ ‖T‖*Real.sqrt ((V:ℝ)+1):=by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs,sq]
  exact_mod_cast bd.trans (Nat.le_ceil _)

#print axioms quadratic_width
#print axioms translated_pair
end Green33UniformSizeWindows
