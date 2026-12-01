import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-! # Values of binary quadratic polynomials over an odd prime field -/

namespace Green5FiniteQuadraticValues

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro he
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
  exact (Nat.le_of_dvd (by decide) hd).not_gt h

theorem diagonal (hp' : 2 < p) (d e f : ZMod p) (hd : d ≠ 0) :
    ∃ x y : ZMod p, x ^ 2 + d * y ^ 2 + e * y + f = 0 := by
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (hp.out.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := (X : (ZMod p)[X]) ^ 2) (g := C d * X ^ 2 + C e * X + C f)
    (degree_X_pow 2) (degree_quadratic hd) hodd
  exact ⟨x, y, by simpa [add_assoc] using h⟩

theorem represents (hp' : 2 < p) (a b c z : ZMod p) (hd : b ^ 2-4 * a*c ≠ 0) :
    ∃ x y : ZMod p, a * x ^ 2 + b * x*y + c * y ^ 2 = z := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by rintro rfl; simp at hd
    refine ⟨(z-c)/b, 1, ?_⟩
    field_simp
    ring
  have hd' : 4 * a*c-b ^ 2 ≠ 0 := fun h ↦ hd (by linear_combination -h)
  obtain ⟨u, v, h⟩ := diagonal hp' (4 * a*c-b ^ 2) 0 (-(4 * a*z)) hd'
  refine ⟨(u-b * v)/(2 * a), v, ?_⟩
  field_simp [ha, two_ne hp']
  linear_combination h

theorem companion_entries (hp' : 2 < p) (t : ZMod p) (hd : t ^ 2 ≠ 4) :
    ∃ a b c : ZMod p, a * (t-a)-b * c = 1 ∧ -c+b+t * (t-a) = t := by
  have hd' : 4-t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  obtain ⟨x, b, h⟩ := diagonal hp' (4-t ^ 2) (2 * t*(t-2)) (4-t ^ 2) hd'
  let a := (x+t * b+t)/2
  refine ⟨a, b, b+t * (t-a)-t, ?_, by ring⟩
  dsimp [a]
  field_simp [two_ne hp']
  linear_combination -h

end Green5FiniteQuadraticValues
