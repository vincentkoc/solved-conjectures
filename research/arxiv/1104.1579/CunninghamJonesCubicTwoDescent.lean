import CunninghamJonesCubicCurve
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Two-descent conditions for rational points on the cubic Jones curve. -/
namespace CunninghamChain.JonesCubicCurve
open Polynomial WeierstrassCurve.Affine
noncomputable section

private theorem no_zero_y (x : ℚ) : x^3+6*x-11≠0 := by
  intro eq
  let f : ℤ[X] := X^3+6*X-11
  have hm : f.Monic := by unfold f; monicity!
  have hx : aeval x f=0 := by simpa [f,_root_.map_ofNat] using eq
  obtain ⟨z,hz⟩ := isInteger_of_is_root_of_monic hm hx
  change (z:ℚ)=x at hz
  subst x
  have e : z^3+6*z-11=0 := by exact_mod_cast eq
  have m : (z:ZMod 5)^3+6*z-11=0 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 5)) e
  exact (by decide : ∀ a : ZMod 5, a^3+6*a-11≠0) z m

private theorem no_half_x (x : ℚ) : x^4-8*x^3-12*x^2+40*x+124≠0 := by
  intro eq
  let f : ℤ[X] := X^4-8*X^3-12*X^2+40*X+124
  have hm : f.Monic := by unfold f; monicity!
  have hx : aeval x f=0 := by simpa [f,_root_.map_ofNat] using eq
  obtain ⟨z,hz⟩ := isInteger_of_is_root_of_monic hm hx
  change (z:ℚ)=x at hz
  subst x
  have e : z^4-8*z^3-12*z^2+40*z+124=0 := by exact_mod_cast eq
  have m : (z:ZMod 16)^4-8*(z:ZMod 16)^3-12*(z:ZMod 16)^2+40*z+124=0 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 16)) e
  exact (by decide : ∀ a : ZMod 16, a^4-8*a^3-12*a^2+40*a+124≠0) z m

private theorem curve_eq {x y : ℚ} (h : curve.Nonsingular x y) : y^2=x^3+6*x-11 := by
  simpa [curve,sub_eq_add_neg] using (curve.equation_iff ..).mp h.1

theorem tangent_nonzero {x y : ℚ} (h : curve.Nonsingular x y) : y ≠ curve.negY x y := by
  have eq := curve_eq h
  intro opp
  have z : y=0 := by simp only [curve,negY,zero_mul,sub_zero] at opp; linarith
  exact no_zero_y x (by simpa [z] using eq.symm)

theorem double_zero_iff (R : curve.Point) : R+R=0 ↔ R=0 := by
  cases R with
  | zero => change (0:curve.Point)+0=0 ↔ 0=0; simp
  | some x y h => rw [Point.add_self_of_Y_ne (tangent_nonzero h)]; exact iff_of_false (by intro e; cases e) (by intro e; cases e)

theorem generator_not_double (R : curve.Point) : R+R≠P := by
  cases R with
  | zero => change (0:curve.Point)+0≠P; rw [zero_add]; intro e; cases e
  | some x y h =>
    have hy := tangent_nonzero h
    rw [Point.add_self_of_Y_ne hy]
    intro eq
    have hx := (Point.some.inj eq).1
    rw [slope_of_Y_ne rfl hy] at hx
    have nz : y≠0 := by intro z; apply hy; simp [curve,negY,z]
    norm_num [curve,addX,negY,sub_neg_eq_add,←two_mul] at hx
    field_simp [nz] at hx
    have he := curve_eq h
    apply no_half_x x
    linear_combination hx+8*(x+1)*he

/-- The listed point has infinite order without a Mordell–Weil computation. -/
theorem generator_multiple_ne {n : ℕ} (pos : 0<n) : n • P ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro zero
    obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' n
    · apply ih k (by omega) (by omega)
      apply (double_zero_iff _).mp
      simpa only [two_mul,add_nsmul] using zero
    · apply generator_not_double (-(k • P))
      simp only [two_mul,add_nsmul,one_nsmul] at zero
      calc
        -(k • P)+ -(k • P) = -(k • P+k • P) := by abel
        _ = P := by rw [eq_neg_of_add_eq_zero_left zero,neg_neg]

#print axioms generator_multiple_ne

#print axioms double_zero_iff
#print axioms generator_not_double
end
end CunninghamChain.JonesCubicCurve
