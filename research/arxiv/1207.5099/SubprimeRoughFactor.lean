import SubprimeGcdBasin

/-! # A factor of the multiplier that survives the entire descent -/

namespace Arxiv.«1207.5099».RayFixedPoints
open DilationBasins

private theorem factor_bound_le {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (k : ℕ) :
    factorBound k s ≤ 2*max s.1 s.2 := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases s with ⟨x,y⟩
    change 0<x at ha
    change 0<y at hb
    have p := divide_positive (s:=(x,y)) ha hb
    have ih' := ih p.1 p.2
    have b := half_bound x y ha hb
    have first : (divideStep (x,y)).1=y := rfl
    have least := Nat.minFac_le (by omega : 0<x+y)
    exact max_le (by dsimp only; omega) (by dsimp only at ih' ⊢; omega)

theorem auxiliary_diagonal (r : ℕ) {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2)
    (hr : max s.1 s.2 ≤ r) :
    ∃ k t : ℕ, k≤2*r ∧ 0<t ∧ (divideStep^[k]) s=(t,t) := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    by_cases eq : s.1=s.2
    · exact ⟨0,s.2,Nat.zero_le _,hb,Prod.ext eq rfl⟩
    · have h₁ := divide_positive ha hb
      have h₂ := divide_positive h₁.1 h₁.2
      have drop := two_step_descent ha hb eq
      obtain ⟨k,t,hk,ht,endpt⟩ := ih h₂.1 h₂.2 (by omega)
      exact ⟨k+2,t,by omega,ht,by rw [Function.iterate_add_apply]; exact endpt⟩

/-- A sufficiently rough factor survives until the original orbit reaches a fixed point. -/
theorem fixed_of_split {b h x y : ℕ} (hb : 0<b) (hh : 1<h) (hx : 0<x) (hy : 0<y)
    (gap : 2*(b*max x y) ≤ h.minFac) :
    ∃ k t : ℕ, k ≤ 2*(b*max x y) ∧ 1<t ∧
      (step^[k]) ((b*h)*x,(b*h)*y)=(t,t) ∧ Function.IsFixedPt step (t,t) := by
  let s : ℕ × ℕ := (b*x,b*y)
  have pos₁ : 0<s.1 := Nat.mul_pos hb hx
  have pos₂ : 0<s.2 := Nat.mul_pos hb hy
  have bound : max s.1 s.2 ≤ b*max x y := max_le
    (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
  obtain ⟨k,t,hk,ht,endpt⟩ := auxiliary_diagonal _ pos₁ pos₂ bound
  have same := iterate_of_test hh k pos₁ pos₂
    ((factor_bound_le pos₁ pos₂ k).trans ((Nat.mul_le_mul_left 2 bound).trans gap))
  rw [endpt] at same
  have big : 1<h*t := by nlinarith
  exact ⟨k,h*t,hk,big,by simpa [dilate,s,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using same,
    dilation_fixed big⟩

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.auxiliary_diagonal
#print axioms Arxiv.«1207.5099».RayFixedPoints.fixed_of_split
