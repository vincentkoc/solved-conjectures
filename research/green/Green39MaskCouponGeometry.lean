import Green39MaskParameterBounds

/-! # Square-root density and the number of disjoint source windows -/

open Real Green39MaskParameterBounds

namespace Green39MaskCouponGeometry

theorem density {p k : ℕ} (hk : 3 ≤ k) (lo : k^2 ≤ p) (hi : p < (k+1)^2) :
    let s := (k:ℝ)/p
    0 < s ∧ 0 < 1-s ∧ 1 ≤ 2*(k:ℝ)*s ∧ (k:ℝ)*s ≤ 1 ∧ (p:ℝ)*s=k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have lp : (k:ℝ)^2 ≤ p := by exact_mod_cast lo
  have hp : (p:ℝ) < ((k:ℝ)+1)^2 := by exact_mod_cast hi
  have pp : 0 < (p:ℝ) := (sq_pos_of_pos kp).trans_le lp
  have h2 : (p:ℝ) ≤ 2*(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-3)]
  dsimp
  refine ⟨div_pos kp pp,sub_pos.mpr ((div_lt_one pp).mpr (by nlinarith)),
    ?_,?_,?_⟩
  · rw [←mul_div_assoc]
    apply (le_div_iff₀ pp).mpr
    nlinarith only [h2]
  · rw [←mul_div_assoc]
    apply (div_le_iff₀ pp).mpr
    nlinarith only [lp]
  · field_simp

theorem length {k m B : ℕ} {h : ℝ} (kp : 1 ≤ k) (hn : 0 ≤ h)
    (ah : 8 ≤ a B*h) (ak : 8 ≤ a B*(k:ℝ))
    (le : (m:ℝ) ≤ (1+a B/8)*(k:ℝ)*h+1) :
    ((m+k-1:ℕ):ℝ) ≤ ((k:ℝ)-1)*(1+a B/2)*h ∧ ((m+k-1:ℕ):ℝ) ≤ 2*(k:ℝ)*h := by
  have x : (1:ℝ) ≤ k := by exact_mod_cast kp
  have pos := positive B
  have sa := (small B).1
  have c₁ := mul_le_mul_of_nonneg_right ah (Nat.cast_nonneg (α:=ℝ) k)
  have c₂ := mul_le_mul_of_nonneg_right ak hn
  have c₃ := mul_le_mul_of_nonneg_right sa hn
  have base : ((m+k-1:ℕ):ℝ)=(m:ℝ)+k-1 := by
    push_cast [Nat.cast_sub (show 1 ≤ m+k by omega)]
    rfl
  have first : ((m+k-1:ℕ):ℝ) ≤ ((k:ℝ)-1)*(1+a B/2)*h := by
    linarith only [base,le,c₁,c₂,c₃,hn]
  refine ⟨first,first.trans ?_⟩
  have q := mul_le_mul_of_nonneg_right (show 1+a B/2 ≤ 2 by linarith) (Nat.cast_nonneg (α:=ℝ) k)
  have h' : ((k:ℝ)-1)*(1+a B/2) ≤ 2*k := by linarith
  exact mul_le_mul_of_nonneg_right h' hn

theorem loss {k l B : ℕ} {h s t : ℝ} (kp : 1 ≤ k) (hn : 0 ≤ h)
    (sp : 0 ≤ s) (tp : 0 < t) (norm : s+t=1) (dense : (k:ℝ)*s ≤ 1)
    (size : (l:ℝ) ≤ ((k:ℝ)-1)*(1+a B/2)*h) :
    (l:ℝ)*s/t ≤ (1+a B/2)*h := by
  have pos := positive B
  have d : ((k:ℝ)-1)*s ≤ t := by linarith only [norm,dense]
  apply (div_le_iff₀ tp).mpr
  have h₁ := mul_le_mul_of_nonneg_right size sp
  have h₂ := mul_le_mul_of_nonneg_right d (show 0 ≤ (1+a B/2)*h by positivity)
  linarith only [h₁,h₂]

theorem windows {p k l : ℕ} {h : ℝ} (kp : 0 < k) (lp : 0 < l) (hn : 0 < h)
    (square : k^2 ≤ p) (thin : 4*h ≤ k) (len : (l:ℝ) ≤ 2*(k:ℝ)*h) :
    k ≤ 4*((p/l:ℕ):ℝ)*h := by
  have div := Nat.div_add_mod p l
  have rem := Nat.mod_lt p lp
  have bound : p ≤ (p/l+1)*l := by rw [Nat.add_mul,one_mul,Nat.mul_comm (p/l)];omega
  have c : (k:ℝ)^2 ≤ (((p/l:ℕ):ℝ)+1)*l := by exact_mod_cast square.trans bound
  have d := mul_le_mul_of_nonneg_left len (show 0 ≤ ((p/l:ℕ):ℝ)+1 by positivity)
  have x : 0 < (k:ℝ) := by exact_mod_cast kp
  have v : (k:ℝ)*k ≤ (2*(((p/l:ℕ):ℝ)+1)*h)*k := by nlinarith only [c,d]
  have reduced := (mul_le_mul_iff_left₀ x).mp v
  linarith only [reduced,thin]

#print axioms density
#print axioms length
#print axioms loss
#print axioms windows

end Green39MaskCouponGeometry
