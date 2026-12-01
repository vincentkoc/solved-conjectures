import Mathlib

/-! Lifting the residue 2 as a square from odd primes to their powers and products. -/

namespace Green23RootsOfTwoModuli

theorem square_iff_dvd (q : ℕ) :
    IsSquare (2 : ZMod q) ↔ ∃ x : ℤ, (q:ℤ) ∣ x^2-2 := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective r
    refine ⟨x, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    linear_combination -hr
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod q), ?_⟩
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    push_cast at e
    linear_combination -e

theorem lift_step {p m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hm : p ∣ m)
    {x : ℤ} (hx : (m:ℤ) ∣ x^2-2) : ∃ y : ℤ, ((m*p:ℕ):ℤ) ∣ y^2-2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun d ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
    simpa only [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using hn
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  obtain ⟨z, hz⟩ := hx
  have hroot := congrArg (fun t : ℤ ↦ (t : ZMod p)) hz
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast, hm0, zero_mul] at hroot
  have ux : (x : ZMod p) ≠ 0 := by intro h; simp [h, hp2] at hroot
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective ((-(z : ZMod p))/(2*(x : ZMod p)))
  have hz0 : (p : ℤ) ∣ z + 2*x*t + m*t^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hm0, zero_mul, add_zero, ht, mul_div_cancel₀ _ (mul_ne_zero hp2 ux), add_neg_cancel]
  obtain ⟨u, hu⟩ := hz0
  refine ⟨x+m*t, u, ?_⟩
  push_cast
  linear_combination hz + (m:ℤ)*hu

theorem lift_prime_power {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : IsSquare (2 : ZMod p)) (e : ℕ) :
    IsSquare (2 : ZMod (p^e)) := by
  rcases e with _ | e
  · rw [pow_zero]; exact ⟨0, Subsingleton.elim _ _⟩
  induction e with
  | zero => rw [show 0+1 = 1 by decide, pow_one]; exact h
  | succ e ih =>
    apply (square_iff_dvd _).mpr
    obtain ⟨x, hx⟩ := (square_iff_dvd _).mp ih
    simpa only [pow_succ p (e+1)] using lift_step hp h2 (dvd_pow_self p (by omega : e+1 ≠ 0)) hx

theorem square_prod {a b : ℕ} (hab : a.Coprime b)
    (ha : IsSquare (2 : ZMod a)) (hb : IsSquare (2 : ZMod b)) : IsSquare (2 : ZMod (a*b)) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let e := ZMod.chineseRemainder hab
  refine ⟨e.symm (u,v), e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply, map_ofNat]
  exact Prod.ext hu hv

end Green23RootsOfTwoModuli
