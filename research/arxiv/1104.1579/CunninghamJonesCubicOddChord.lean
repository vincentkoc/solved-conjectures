import CunninghamJonesCubicChord
import CunninghamJonesCubicCurve

/-! Translation by a rational point with projective denominator divisible by eight. -/
namespace CunninghamChain.JonesCubicCurve
open WeierstrassCurve.Affine
noncomputable section

private theorem cross_odd {A c a d : ℤ} (hA : Odd A) (hc : Odd c) (hd : Even d) :
    Odd (A*c-d^2*a) := (hA.mul hc).sub_even ((hd.pow_of_ne_zero (by decide : (2:ℕ)≠0)).mul_right _)

private theorem odd_ne_zero {a : ℤ} (h : Odd a) : (a:ℚ)≠0 := by
  exact_mod_cast (show a≠0 by obtain ⟨j,hj⟩ := h; omega)

theorem general_chord {x y : ℚ} (eq : y^2=x^3+6*x-11) (hit : divisibleY x y)
    (A B s : ℤ) (oddA : Odd A) (hs : s≠0)
    (eqB : B^2=A^3+6*A*(8*s)^4-11*(8*s)^6) :
    let d : ℚ := 8*s
    let m := ((B:ℚ)/d^3-y)/(A/d^2-x)
    let X := m^2-x-A/d^2
    divisibleY X (m*(x-X)-y) := by
  obtain ⟨a,b,c,odd,rfl,rfl⟩ := hit
  let d : ℤ := 8*s
  let D := A*c-d^2*a
  let U := A^2*a*c-16*B*b*c*d + A*d^2*(a^2+6*c^2) + d^4*(6*a*c-22*c^2)
  let K := 2*B*b*c^2-A*(3*a^2*c+6*c^3)*s + (a^3-6*a*c^2+22*c^3)*64*s^3
  have od : Odd D := cross_odd oddA odd (show Even d from ⟨4*s,by dsimp [d]; ring⟩)
  have cn := odd_ne_zero odd
  have dn := odd_ne_zero od
  have dz : (d:ℚ)≠0 := by exact_mod_cast mul_ne_zero (by decide : (8:ℤ)≠0) hs
  have nz : (A:ℚ)*c-(d:ℚ)^2*a≠0 := by simpa only [D,Int.cast_sub,Int.cast_mul,Int.cast_pow] using dn
  have base : 64*(b:ℚ)^2*c=(a:ℚ)^3+6*a*c^2-11*c^3 := by
    field_simp [cn] at eq;linear_combination eq
  have sq : (B:ℚ)^2=(A:ℚ)^3+6*A*(d:ℚ)^4-11*(d:ℚ)^6 := by exact_mod_cast eqB
  let m : ℚ := ((B:ℚ)/(d:ℚ)^3-8*b/c)/(A/(d:ℚ)^2-a/c)
  have slopeD : m=((B:ℚ)*c-8*b*(d:ℚ)^3)/((d:ℚ)*D) := by
    unfold m D;push_cast;field_simp [cn,dz,nz]
  have pol : ((B:ℚ)*c-8*b*(d:ℚ)^3)^2*c-((d:ℚ)^2*a+A*(c:ℚ))*(D:ℚ)^2=
      (d:ℚ)^2*c*(U:ℚ) := by
    unfold D U;push_cast
    linear_combination (c:ℚ)^3*sq+(d:ℚ)^6*base
  have del : (a:ℚ)*(D:ℚ)^2-c*(U:ℚ)=8*(d:ℚ)*(K:ℚ) := by
    unfold D U K d;push_cast;ring
  have xx : m^2-(a:ℚ)/c-A/(d:ℚ)^2=(U:ℚ)/(D:ℚ)^2 := by
    rw [slopeD]
    field_simp [cn,dn,dz]
    linear_combination pol
  have castD : (d:ℚ)=8*s := by simp [d]
  dsimp only
  rw [←castD]
  change divisibleY (m^2-(a:ℚ)/c-A/(d:ℚ)^2) (m*((a:ℚ)/c-(m^2-(a:ℚ)/c-A/(d:ℚ)^2))-8*b/c)
  rw [xx]
  refine ⟨U*c*D,(B*c-8*b*d^3)*K-b*D^3,c*D^3,odd.mul (od.pow),?_,?_⟩
  · push_cast;field_simp [cn,dn]
  · have diff : (a:ℚ)/c-(U:ℚ)/(D:ℚ)^2=8*(d:ℚ)*(K:ℚ)/(c*(D:ℚ)^2) := by
      field_simp [cn,dn];linear_combination del
    rw [diff,slopeD]
    push_cast;field_simp [cn,dn,dz]

#print axioms general_chord
end
end CunninghamChain.JonesCubicCurve
