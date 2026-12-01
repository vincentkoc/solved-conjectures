import Green51GroupedMaskParameters

/-! # Choosing the number of classes and complementary widths in each bin -/

open scoped Pointwise

namespace Green51SharedLines

theorem bin_parameters (m b e y d R : ℕ) (axes : 2*(max b e+6) ≤ m)
    (count : y ≤ d*R^2) (heavy : b < e → y*2^e ≤ 2*d) (thin : 16*d*2^(b+6) ≤ 2^m) :
    let q := 2^m
    let h := 2^(max b e)
    let w := 2^(max b e+6)
    let u := 2^(m-(max b e+6))
    ∃ g : ℕ,0 < g ∧
      (2*min d (h+(y*h+d)/g)*((q-1)*w)+h*(u+w)*q)*4 ≤ (q-1)*q ∧
      g*u+y*w ≤ 2^(m-(b+6))+d*(R^2*2^(b+6)+256) := by
  let q : ℕ := 2^m
  let l := max b e
  let h : ℕ := 2^l
  let w : ℕ := 2^(l+6)
  let u : ℕ := 2^(m-(l+6))
  change ∃ g : ℕ,0 < g ∧
      (2*min d (h+(y*h+d)/g)*((q-1)*w)+h*(u+w)*q)*4 ≤ (q-1)*q ∧
      g*u+y*w ≤ 2^(m-(b+6))+d*(R^2*2^(b+6)+256)
  have haxes : 2*(l+6) ≤ m := axes
  have spl : u*w=q := by
    dsimp [u,w,q];rw [←pow_add];congr 1;omega
  have width : w=64*h := by dsimp [w,h];rw [pow_add];ring
  have sq : w*w ≤ q := by
    dsimp [w,q];rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega
  have units : q ≤ 2*(q-1) := by
    have ge : 2^1 ≤ q := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ m)
    omega
  have common := (complementary_room spl width sq).2
  have us : u ≤ 2^(m-(b+6)) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.add_le_add_right (le_max_left b e) 6) m)
  by_cases small : e ≤ b
  · have wl : w=2^(b+6) := by simp [w,l,max_eq_left small]
    refine ⟨1,by decide,phase_room ?_ common units,?_⟩
    · calc
        _ ≤ 16*d*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 (min_le_left ..))
        _ ≤ q := by simpa only [wl] using thin
    · rw [one_mul,wl]
      have t := Nat.mul_le_mul_right (2^(b+6)) count
      have step : y*2^(b+6) ≤ d*(R^2*2^(b+6)+256) := by
        rw [Nat.mul_add,←Nat.mul_assoc]
        omega
      exact Nat.add_le_add us step
  · have cap : y*h ≤ 2*d := by
      simpa only [h,l,max_eq_right (le_of_not_ge small)] using heavy (lt_of_not_ge small)
    let g := 1+128*d*w/q
    have bnd := grouped_budget (by dsimp [q];positivity) (by dsimp [w];positivity) spl width sq cap
    refine ⟨g,by dsimp [g];positivity,phase_room ?_ common units,?_⟩
    · exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 (min_le_right ..))).trans bnd.1
    · apply bnd.2.trans
      apply Nat.add_le_add us
      calc
        256*d = d*256 := Nat.mul_comm _ _
        _ ≤ d*(R^2*2^(b+6)+256) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end Green51SharedLines

#print axioms Green51SharedLines.bin_parameters
