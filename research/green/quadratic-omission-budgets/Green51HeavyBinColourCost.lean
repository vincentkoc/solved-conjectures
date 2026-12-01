import Green51GroupedMaskParameters

/-! # Charging the light and heavy omission bins separately -/

open scoped Pointwise

namespace Green51SharedLines

theorem charged_parameters (m b i y d R : ℕ) (axes : 2*(b+i+6) ≤ m)
    (count : y ≤ d*R^2) (heavy : 0 < i → y*2^(b+i) ≤ 2*d) (thin : 16*d*2^(b+6) ≤ 2^m) :
    let q := 2^m
    let h := 2^(b+i)
    let w := 2^(b+i+6)
    let u := 2^(m-(b+i+6))
    ∃ g : ℕ,0 < g ∧
      (2*min d (h+(y*h+d)/g)*((q-1)*w)+h*(u+w)*q)*4 ≤ (q-1)*q ∧
      g*u+y*w ≤ u+(if i=0 then d*R^2*2^(b+6) else 256*d) := by
  let q : ℕ := 2^m
  let l := b+i
  let h : ℕ := 2^l
  let w : ℕ := 2^(l+6)
  let u : ℕ := 2^(m-(l+6))
  change ∃ g : ℕ,0 < g ∧
      (2*min d (h+(y*h+d)/g)*((q-1)*w)+h*(u+w)*q)*4 ≤ (q-1)*q ∧
      g*u+y*w ≤ u+(if i=0 then d*R^2*2^(b+6) else 256*d)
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
  by_cases small : i=0
  · have wl : w=2^(b+6) := by simp [w,l,small]
    refine ⟨1,by decide,phase_room ?_ common units,?_⟩
    · calc
        _ ≤ 16*d*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 (min_le_left ..))
        _ ≤ q := by simpa only [wl] using thin
    · rw [one_mul,wl,if_pos small]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _
  · have cap : y*h ≤ 2*d := heavy (Nat.pos_of_ne_zero small)
    let g := 1+128*d*w/q
    have bnd := grouped_budget (by dsimp [q];positivity) (by dsimp [w];positivity) spl width sq cap
    refine ⟨g,by dsimp [g];positivity,phase_room ?_ common units,?_⟩
    · exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 (min_le_right ..))).trans bnd.1
    · simpa only [if_neg small] using bnd.2

end Green51SharedLines

#print axioms Green51SharedLines.charged_parameters
