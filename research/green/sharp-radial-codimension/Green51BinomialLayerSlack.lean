import Green51MonotoneDistanceCapacity

/-! # Gaps between large binomial layers dominate the small tail -/

open scoped Pointwise

namespace Green51RadialBoundary

open Green51SymmetricLayers

theorem tail_small {n u : ℕ} (room : 4*u ≤ n+1) : ballSum n u ≤ n.choose u := by
  induction u with
  | zero => simp [ballSum,totalWeight]
  | succ u ih =>
    rw [ball_succ]
    have a := ih (by omega)
    have b := triple_step (n:=n) (i:=u) room
    omega

theorem two_steps {n u : ℕ} (big : 8*(u+2)^2 ≤ n) :
    (n+1)*n.choose u ≤ n.choose (u+2) := by
  have enough : 2*((u+1)*(u+2)) ≤ n-u := by
    have lo : u ≤ n := by nlinarith
    have := Nat.sub_add_cancel lo
    nlinarith
  have left : n+1 ≤ 2*(n-u-1) := by
    have lo : 2*u+3 ≤ n := by nlinarith
    omega
  have factor : (n+1)*((u+1)*(u+2)) ≤ (n-u)*(n-(u+1)) := calc
    _ ≤ (2*(n-u-1))*((u+1)*(u+2)) := Nat.mul_le_mul_right _ left
    _ = (2*((u+1)*(u+2)))*(n-u-1) := by ring
    _ ≤ (n-u)*(n-(u+1)) := by simpa only [Nat.sub_sub] using Nat.mul_le_mul_right (n-u-1) enough
  have a := Nat.choose_succ_right_eq n u
  have b : n.choose (u+2)*(u+2) = n.choose (u+1)*(n-(u+1)) := Nat.choose_succ_right_eq n (u+1)
  apply Nat.le_of_mul_le_mul_right (c:=(u+1)*(u+2)) _ (by positivity)
  calc
    _ = n.choose u*((n+1)*((u+1)*(u+2))) := by ring
    _ ≤ n.choose u*((n-u)*(n-(u+1))) := Nat.mul_le_mul_left _ factor
    _ = (n.choose u*(n-u))*(n-(u+1)) := by ring
    _ = (n.choose (u+2)*(u+2))*(u+1) := by rw [← a,b]; ring
    _ = _ := by ring

theorem large_gap {n u i : ℕ} (big : 8*(u+2)^2 ≤ n) (below : u+2 ≤ i) (fit : 2*i+2 ≤ n) :
    n.choose i + ballSum n u ≤ n.choose (i+1) := by
  have tail := tail_small (n:=n) (u:=u) (by nlinarith)
  have gain := (two_steps big).trans (binomial_monotone n (u+2) i below (by omega))
  have pay : (ballSum n u)*(i+1) ≤ n.choose i := calc
    _ ≤ n.choose u*(n+1) := Nat.mul_le_mul tail (by omega)
    _ ≤ _ := by simpa only [Nat.mul_comm] using gain
  apply Nat.le_of_mul_le_mul_right (c:=i+1) _ (by positivity)
  calc
    _ = n.choose i*(i+1) + ballSum n u*(i+1) := Nat.add_mul ..
    _ ≤ n.choose i*(i+1) + n.choose i := Nat.add_le_add_left pay _
    _ = n.choose i*(i+2) := by ring
    _ ≤ n.choose i*(n-i) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.choose_succ_right_eq n i).symm

end Green51RadialBoundary

#print axioms Green51RadialBoundary.tail_small
#print axioms Green51RadialBoundary.two_steps
#print axioms Green51RadialBoundary.large_gap
