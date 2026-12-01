import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Factor-pair coordinates on the modular conic attached to a translated square run. -/

set_option pp.fullNames true

namespace Buchi.ConicWindow

variable {K : Type*} [Field K]

def conic (a : K) := {z : K × K // z.2^2 = z.1^2 + a}

noncomputable def point (a : K) (u : Kˣ) : K × K :=
  ((a / (u:K) - (u:K))/2,(a / (u:K) + (u:K))/2)

theorem point_on (a : K) (u : Kˣ) (odd : (2:K) ≠ 0) :
    (point a u).2^2 = (point a u).1^2 + a := by
  dsimp [point]
  field_simp [odd,u.ne_zero]
  ring

noncomputable def pointsEquiv (a : K) (nz : a ≠ 0) (odd : (2:K) ≠ 0) : Kˣ ≃ conic a where
  toFun u := ⟨point a u,point_on a u odd⟩
  invFun z := Units.mk0 (z.val.2-z.val.1) (by
    intro eq
    exact nz (by have h := z.property; rw [sub_eq_zero.mp eq] at h; linear_combination -h))
  left_inv u := by
    apply Units.ext
    change (point a u).2 - (point a u).1 = (u:K)
    dsimp [point]
    field_simp [odd,u.ne_zero]
    ring
  right_inv z := by
    rcases z with ⟨⟨x,y⟩,h⟩
    change y^2 = x^2 + a at h
    have yn : y-x ≠ 0 := by
      intro eq
      rw [sub_eq_zero.mp eq] at h
      exact nz (by linear_combination -h)
    have div : a / (y-x) = y+x := (div_eq_iff yn).mpr (by linear_combination -h)
    apply Subtype.ext
    apply Prod.ext
    · change (a/(y-x)-(y-x))/2=x
      rw [div]
      field_simp [odd]
      ring
    · change (a/(y-x)+(y-x))/2=y
      rw [div]
      field_simp [odd]
      ring

#print axioms Buchi.ConicWindow.point_on
#print axioms Buchi.ConicWindow.pointsEquiv

end Buchi.ConicWindow
