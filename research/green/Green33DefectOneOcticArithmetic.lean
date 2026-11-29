import Mathlib

/-! In the real subfield of the eighth cyclotomic field, a square that
is an odd rational integer is already the square of an integer. Successive
squaring relations then put it strictly between consecutive squares. -/
namespace Green33FiniteDefectOne

private theorem between (v w:ℤ) (pos:1≤v) (low:v^2<w^2) (high:w^2<(v+1)^2):False:=by
  by_cases h:|w|≤v
  · have k:=mul_self_le_mul_self (abs_nonneg w) h
    nlinarith only [k,low,sq_abs w]
  have k:=mul_self_le_mul_self (show 0≤v+1 by omega) (show v+1≤|w| by omega)
  nlinarith only [k,high,sq_abs w]

theorem octic_impossible (k u v a b:ℤ) (large:7≤k) (hu:u^2=1)
    (h4:v^2+u=k+1) (h8:a^2+2*b^2+v=k+1) (cross:a*b=0) (odd:Odd k):False:=by
  have unit:u=1 ∨ u= -1:=by
    have h:(u-1)*(u+1)=0:=by nlinarith only [hu]
    rcases mul_eq_zero.mp h with e|e <;> omega
  have fv:Odd v:=by
    rcases odd with ⟨j,hj⟩
    rcases Int.even_or_odd v with ⟨x,hx⟩|h
    · have eq:v^2=4*x^2:=by rw [hx];ring
      rcases unit with h|h <;> omega
    exact h
  have bz:b=0:=by
    rcases mul_eq_zero.mp cross with hz|hz
    · rw [hz] at h8
      obtain ⟨t,ht⟩:=fv
      obtain ⟨j,hj⟩:=odd
      norm_num at h8
      omega
    exact hz
  rw [bz] at h8
  have vp:3≤|v|:=by
    by_contra! sm
    have lo:0≤|v|:=abs_nonneg _
    have upper:=mul_self_le_mul_self lo (show |v|≤2 by omega)
    nlinarith only [upper,sq_abs v,large,h4,show u≤1 by omega]
  have h:v=|v| ∨ v= -|v|:=by rcases le_or_gt 0 v with h|h;exact Or.inl (abs_of_nonneg h).symm;exact Or.inr (by rw [abs_of_neg h,neg_neg])
  rcases h with sign|sign
  · apply between (|v|-1) a (by omega) <;> nlinarith only [h8,h4,hu,sq_abs v,sign,vp,show -1≤u by omega,show u≤1 by omega]
  · apply between |v| a (by omega) <;> nlinarith only [h8,h4,hu,sq_abs v,sign,vp,show -1≤u by omega,show u≤1 by omega]

#print axioms octic_impossible
end Green33FiniteDefectOne
