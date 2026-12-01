import Mathlib

/-! Restrictions on the difference of the legs of a primitive Pythagorean triple. -/

namespace Green23PrimitiveCongruentLegs

theorem even_step_impossible {x y z : ℤ} (h : PythagoreanTriple x y z) (hc : Int.gcd x y = 1)
    (he : x ≡ y [ZMOD 2]) : False := by
  have ho := h.even_odd_of_coprime hc
  change x % 2 = y % 2 at he
  omega

theorem square_two_of_common_unit {R : Type*} [CommRing R] {a b c : R}
    (he : a*a+b*b=c*c) (hab : a=b) (hu : IsUnit a) : IsSquare (2:R) := by
  obtain ⟨u, rfl⟩ := hu
  subst b
  refine ⟨c*↑(u⁻¹), ?_⟩
  calc
    (2:R) = (2*↑u*↑u)*(↑(u⁻¹)*↑(u⁻¹)) := by simp [mul_assoc, mul_left_comm, mul_comm]
    _ = (c*↑(u⁻¹))*(c*↑(u⁻¹)) := by
      have e : 2*(u:R)*↑u = c*c := by linear_combination he
      rw [e]; ring

theorem prime_of_congruent_legs {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (h : PythagoreanTriple x y z) (hc : Int.gcd x y = 1) (he : x ≡ y [ZMOD (p:ℤ)]) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have htwo : p ≠ 2 := by
    rintro rfl
    exact even_step_impossible h hc he
  have eqr : (x : ZMod p) = (y : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr he
  have hx : (x : ZMod p) ≠ 0 := by
    intro hz
    have hy := eqr.symm.trans hz
    have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz
    have dy := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    have dxy := Int.dvd_gcd dx dy
    rw [hc] at dxy
    exact hp.not_dvd_one (by exact_mod_cast dxy)
  apply (ZMod.exists_sq_eq_two_iff htwo).mp
  apply square_two_of_common_unit (a := (x : ZMod p)) (b := (y : ZMod p)) (c := (z : ZMod p)) _ eqr (isUnit_iff_ne_zero.mpr hx)
  simpa only [Int.cast_add, Int.cast_mul] using congrArg (fun t : ℤ ↦ (t : ZMod p)) h.eq

theorem even_parameter {t : ℤ} (ht : t % 2 = 0) :
    PythagoreanTriple (t^2-1) (2*t) (t^2+1) ∧ Int.gcd (t^2-1) (2*t) = 1 := by
  apply PythagoreanTriple.coprime_classification.mpr
  exact ⟨t, 1, Or.inl ⟨by ring, by ring⟩, Or.inl (by ring), by simp, Or.inl ⟨ht, by decide⟩⟩

theorem same_residue_of_root {q : ℕ} {t : ℤ} (hr : ((t : ZMod q) - 1)^2 = 2) :
    t^2 - 1 ≡ 2*t [ZMOD (q:ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  linear_combination hr

end Green23PrimitiveCongruentLegs
