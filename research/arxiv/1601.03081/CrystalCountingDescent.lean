import FormalConjectures.Arxiv.«1601.03081».UniqueCrystalComponents

/-! The quadratic curve of Abrate, Barbero, Cerruti and Murru in half-successor
coordinates, together with Vieta descent for its growing rows. -/

namespace Arxiv.«1601.03081».CrystalFrequency

def OnRow (q x y : ℕ) : Prop := ((x : ℤ) + y - 1)^2 = (q : ℤ)*x*y

def row (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => q
  | i + 2 => (q-2) * row q (i+1) + 2 - row q i

theorem half_coordinates {n a b : ℕ} (h : IsCrystalWithComponents n a b) (ord : a ≤ b) :
    ∃ x y q : ℕ, 2 ≤ x ∧ x ≤ y ∧ a = 2*x-1 ∧ b = 2*y-1 ∧ OnRow q x y := by
  obtain ⟨ho, ha, hb, rfl, q, eq⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  obtain ⟨oa, ob⟩ := Nat.odd_mul.mp ho
  obtain ⟨u, rfl⟩ := oa
  obtain ⟨v, rfl⟩ := ob
  refine ⟨u+1, v+1, q, by omega, by omega, by omega, by omega, ?_⟩
  unfold OnRow
  zify at eq
  push_cast
  linarith only [eq]

private theorem previous {q x y : ℕ} (hq : 2 ≤ q) (hx : 1 < x) (xy : x ≤ y)
    (on : OnRow q x y) :
    ∃ z : ℕ, 0 < z ∧ z < x ∧ OnRow q z x ∧ y + z = (q-2)*x+2 := by
  let w : ℤ := ((q : ℤ)-2)*x+2-y
  have e := on
  unfold OnRow at e
  have prod : (y : ℤ)*w = ((x : ℤ)-1)^2 := by dsimp [w]; linear_combination -e
  have xp : (1 : ℤ) < x := by exact_mod_cast hx
  have yp : (0 : ℤ) < y := by exact_mod_cast (show 0 < y by omega)
  have wp : 0 < w := pos_of_mul_pos_right (prod ▸ sq_pos_of_pos (by omega)) yp.le
  have small : w < (x : ℤ) := by
    apply lt_of_mul_lt_mul_left (a := (y : ℤ)) _ yp.le
    have yo : (x : ℤ) ≤ y := by exact_mod_cast xy
    nlinarith [mul_nonneg (sub_nonneg.mpr yo) (show (0 : ℤ) ≤ x by omega)]
  let z := w.toNat
  have cast : (z : ℤ) = w := Int.toNat_of_nonneg wp.le
  refine ⟨z, by omega, by omega, ?_, ?_⟩
  · unfold OnRow
    rw [cast]
    dsimp [w]
    linear_combination e
  · zify [hq]
    rw [cast]
    dsimp [w]
    ring

theorem row_covers {q x y : ℕ} (hq : 2 ≤ q) (hx : 0 < x) (xy : x ≤ y)
    (on : OnRow q x y) : ∃ i, row q i = x ∧ row q (i+1) = y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases base : x=1
    · subst x
      have h := on
      simp [OnRow] at h
      have eq : y=q := by
        have hy : (0:ℤ) < y := by exact_mod_cast (show 0<y by omega)
        have e : (y : ℤ)*(y-q)=0 := by nlinarith only [h]
        rcases mul_eq_zero.mp e with z | z <;> omega
      exact ⟨0, rfl, eq.symm⟩
    · obtain ⟨z, p, sm, h, rel⟩ := previous hq (by omega) xy on
      obtain ⟨i, iz, ix⟩ := ih z sm p sm.le h
      exact ⟨i+1, ix, by change (q-2)*row q (i+1)+2-row q i=y; rw [iz,ix,← rel]; omega⟩

#print axioms Arxiv.«1601.03081».CrystalFrequency.half_coordinates
#print axioms Arxiv.«1601.03081».CrystalFrequency.row_covers

end Arxiv.«1601.03081».CrystalFrequency
