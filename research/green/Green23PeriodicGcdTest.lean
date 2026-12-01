import Green23PrimitiveChartCriterion
import Green23PositiveLegPairs

/-! An exact finite test at each gcd for any periodic colouring, including coarsenings. -/

namespace Green23PeriodicGcdTest

open Green23ResidueCharts Green23PrimitiveChartCriterion

def AtGcd {m : ℕ} (P : ZMod m → ZMod m → Prop) (d B : ℕ) : Prop :=
  ∃ x y : ℕ, B < x ∧ B < y ∧ x.gcd y = d ∧ IsSquare (x^2+y^2) ∧ P x y

theorem divide_legs {m d : ℕ} {P : ZMod m → ZMod m → Prop} (h : AtGcd P d 0) :
    Occurs (fun a b ↦ P ((d:ZMod m)*a) ((d:ZMod m)*b)) 0 := by
  obtain ⟨x,y,hx,hy,hg,⟨z,hz⟩,hp⟩ := h
  have hd : 0 < d := hg ▸ Nat.gcd_pos_of_pos_left y hx
  have dx : d ∣ x := hg ▸ Nat.gcd_dvd_left x y
  have dy : d ∣ y := hg ▸ Nat.gcd_dvd_right x y
  have ex := Nat.mul_div_cancel' dx
  have ey := Nat.mul_div_cancel' dy
  have ht : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa only [pow_two] using hz)
  have h' := ht.normalize.eq
  rw [Int.gcd_natCast_natCast, hg, ← Int.natCast_div, ← Int.natCast_div, ← Int.natCast_div] at h'
  have eq : (x/d)*(x/d)+(y/d)*(y/d)=(z/d)*(z/d) := by exact_mod_cast h'
  refine ⟨x/d,y/d,?_,?_,?_,⟨z/d,by simpa only [pow_two] using eq⟩,?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hx dx) hd
  · exact Nat.div_pos (Nat.le_of_dvd hy dy) hd
  · simpa only [hg] using (Nat.coprime_div_gcd_div_gcd (m := x) (n := y) (hg.symm ▸ hd))
  · simpa only [← Nat.cast_mul,ex,ey] using hp

theorem multiply_legs {m d B : ℕ} (hd : 0 < d) {P : ZMod m → ZMod m → Prop}
    (h : Occurs (fun a b ↦ P ((d:ZMod m)*a) ((d:ZMod m)*b)) B) : AtGcd P d B := by
  obtain ⟨x,y,hx,hy,hg,⟨z,hz⟩,hp⟩ := h
  refine ⟨d*x,d*y,hx.trans_le (Nat.le_mul_of_pos_left _ hd),
    hy.trans_le (Nat.le_mul_of_pos_left _ hd),by rw [Nat.gcd_mul_left,hg.gcd_eq_one,mul_one],
    ⟨d*z,?_⟩,by simpa only [Nat.cast_mul] using hp⟩
  calc
    _ = d^2*(x^2+y^2) := by ring
    _ = _ := by rw [hz]; ring

theorem gcd_test {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (P : ZMod m → ZMod m → Prop) :
    let t := Tested (fun a b ↦ P ((d:ZMod m)*a) ((d:ZMod m)*b))
    (AtGcd P d 0 ↔ t) ∧ (t ↔ ∀ B, AtGcd P d B) := by
  let Q := fun a b : ZMod m ↦ P ((d:ZMod m)*a) ((d:ZMod m)*b)
  have forward : AtGcd P d 0 → Tested Q := fun h ↦ reduce_pair hm (divide_legs h)
  have backward : Tested Q → ∀ B, AtGcd P d B := fun h B ↦ multiply_legs hd (realize_chart hm h B)
  exact ⟨⟨forward,fun h ↦ backward h 0⟩,⟨backward,fun h ↦ forward (h 0)⟩⟩

theorem periodic_colour_criterion {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (c : ZMod m → Fin k) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.gcd y = d ∧ IsSquare (x^2+y^2) ∧ c x = c y) ↔
    Tested (fun a b ↦ c ((d:ZMod m)*a) = c ((d:ZMod m)*b)) :=
  (gcd_test hm hd (fun a b ↦ c a = c b)).1

end Green23PeriodicGcdTest
