import Mathlib

/-! The slope of a secant to a sheared parabola identifies its parameter interval. -/
namespace Green68ShearedParabolaChords

def ordinate {F : Type*} [CommRing F] (u x : F) := x^2+u*x

theorem secant {F : Type*} [Field F] {u x y a b : F} (distinct : x ≠ y)
    (hx : ordinate u x = a*x+b) (hy : ordinate u y = a*y+b) : a=u+x+y := by
  have h : (x-y)*(u+x+y-a)=0 := by
    dsimp [ordinate] at hx hy
    linear_combination hx-hy
  have e := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr distinct)
  linear_combination -e

theorem third {F : Type*} [Field F] {u x y z a b : F} (xy : x ≠ y) (xz : x ≠ z)
    (hx : ordinate u x = a*x+b) (hy : ordinate u y = a*y+b)
    (hz : ordinate u z = a*z+b) : y=z := by
  linear_combination -(secant xy hx hy)+(secant xz hx hz)

theorem band_unique {p M s i j x y v w : ℕ} (budget : 2*M*s < p)
    (hi : i < s) (hj : j < s) (x1 : 1 ≤ x) (y1 : 1 ≤ y) (v1 : 1 ≤ v) (w1 : 1 ≤ w)
    (xM : x ≤ M) (yM : y ≤ M) (vM : v ≤ M) (wM : w ≤ M)
    (same : ((2*M*i+x+y:ℕ):ZMod p)=((2*M*j+v+w:ℕ):ZMod p)) : i=j := by
  have bound (t a b : ℕ) (ht : t < s) (ha : a ≤ M) (hb : b ≤ M) :
      2*M*t+a+b ≤ 2*M*s := by
    have h := Nat.mul_le_mul_left (2*M) (show t+1 ≤ s by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have small₁ := (bound i x y hi xM yM).trans_lt budget
  have small₂ := (bound j v w hj vM wM).trans_lt budget
  have eqn := (ZMod.natCast_eq_natCast_iff _ _ _).mp same
  change (2*M*i+x+y)%p=(2*M*j+v+w)%p at eqn
  rw [Nat.mod_eq_of_lt small₁,Nat.mod_eq_of_lt small₂] at eqn
  rcases lt_trichotomy i j with h|h|h
  · have step := Nat.mul_le_mul_left (2*M) (show i+1 ≤ j by omega)
    rw [Nat.mul_add,Nat.mul_one] at step
    omega
  · exact h
  · have step := Nat.mul_le_mul_left (2*M) (show j+1 ≤ i by omega)
    rw [Nat.mul_add,Nat.mul_one] at step
    omega

#print axioms Green68ShearedParabolaChords.ordinate
#print axioms Green68ShearedParabolaChords.secant
#print axioms Green68ShearedParabolaChords.third
#print axioms Green68ShearedParabolaChords.band_unique
end Green68ShearedParabolaChords
