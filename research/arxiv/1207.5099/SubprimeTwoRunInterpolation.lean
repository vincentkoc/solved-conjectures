import SubprimeTwoRunReturn

/-! Affine interpolation in each of the six independent parameters of a two-run return. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

inductive Axis | t | s | p | q | u | v
deriving DecidableEq, Repr, Inhabited

def axes : List Axis := [.t,.s,.p,.q,.u,.v]

@[simp] theorem mem_axes (i : Axis) : i∈axes := by cases i <;> decide

def chi (X : Axis→ℚ) : ℚ := characteristic (X .t) (X .s) (X .p) (X .q) (X .u) (X .v)

set_option maxHeartbeats 3000000 in
theorem interpolate (X : Axis→ℚ) (i : Axis) (a b h : ℚ) :
    chi (Function.update X i ((1-h)*a+h*b)) =
      (1-h)*chi (Function.update X i a)+h*chi (Function.update X i b) := by
  cases i <;>
    simp [chi,Function.update,characteristic,block,averageMatrix,nodeMatrix,LinearPair.comp] <;> ring

theorem signed_between (X : Axis→ℚ) (i : Axis) (a b sign : ℚ) (ha : a≤X i) (hb : X i≤b)
    (hl : 0<sign*chi (Function.update X i a)) (hu : 0<sign*chi (Function.update X i b)) :
    0<sign*chi X := by
  by_cases he : a=b
  · have hax : a=X i := by linarith
    simpa [hax] using hl
  have hd : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let h := (X i-a)/(b-a)
  have h₀ : 0≤h := div_nonneg (sub_nonneg.mpr ha) hd.le
  have h₁ : h≤1 := (div_le_one hd).mpr (by linarith)
  have hx : (1-h)*a+h*b=X i := by dsimp [h]; field_simp [ne_of_gt hd]; ring
  have hh := interpolate X i a b h
  rw [hx,Function.update_eq_self] at hh
  rw [hh]
  by_cases hz : h=0
  · simpa [hz] using hl
  have hpos : 0<h := lt_of_le_of_ne h₀ (Ne.symm hz)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) hl.le,mul_pos hpos hu]

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.signed_between
