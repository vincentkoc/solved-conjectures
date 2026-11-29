import Mathlib.Tactic

/-! Chord addition by the fourth multiple on the Jones elliptic curve at the prime two. -/
namespace CunninghamChain.JonesCubicCurve
noncomputable section

def divisibleY (x y : ℚ) : Prop :=
  ∃ a b c : ℤ, Odd c ∧ x=a/c ∧ y=8*b/c

/-- Translation by either sign of (89/64, −93/512) preserves 2-integrality
of both coordinates and divisibility of the second coordinate by eight. -/
theorem chord_preserves {x y : ℚ} (eq : y^2=x^3+6*x-11) (h : divisibleY x y)
    (B : ℤ) (hB : B^2=93^2) :
    let m := ((B:ℚ)/512-y)/(89/64-x)
    let X := m^2-x-89/64
    divisibleY X (m*(x-X)-y) := by
  obtain ⟨a,b,c,odd,rfl,rfl⟩ := h
  let D := 89*c-64*a
  let U := 89^2*a*c-128*B*b*c+64*89*(a^2+6*c^2)+4096*(6*a*c-22*c^2)
  let K := 2*B*b*c^2-89*(3*a^2*c+6*c^3)+64*(a^3-6*a*c^2+22*c^3)
  have od : Odd D := by obtain ⟨k,h⟩ := odd; exact ⟨89*k-32*a+44,by unfold D; omega⟩
  have cn : (c:ℚ)≠0 := by exact_mod_cast (show c≠0 by obtain ⟨k,h⟩ := odd; omega)
  have dn : (D:ℚ)≠0 := by exact_mod_cast (show D≠0 by obtain ⟨k,h⟩ := od; omega)
  have d' : 89*(c:ℚ)-64*a≠0 := by simpa [D] using dn
  have base : (64:ℚ)*(b:ℚ)^2*c=(a:ℚ)^3+6*a*c^2-11*c^3 := by
    field_simp [cn] at eq
    linear_combination eq
  have sq : (B:ℚ)^2=93^2 := by exact_mod_cast hB
  let m : ℚ := ((B:ℚ)/512-8*b/c)/(89/64-a/c)
  have slope : m=((B:ℚ)*c-4096*b)/(8*(89*c-64*a)) := by
    unfold m
    field_simp [cn,d']
    ring
  have slopeD : m=((B:ℚ)*c-4096*b)/(8*(D:ℚ)) := by simpa [D] using slope
  have pol : ((B:ℚ)*c-4096*b)^2*c-(64*a+89*(c:ℚ))*(D:ℚ)^2=64*c*(U:ℚ) := by
    unfold D U
    push_cast
    linear_combination (c:ℚ)^3*sq+262144*base
  have del : (a:ℚ)*(D:ℚ)^2-c*(U:ℚ)=64*(K:ℚ) := by
    unfold D U K
    push_cast
    ring
  have xx : m^2-(a:ℚ)/c-89/64=(U:ℚ)/(D:ℚ)^2 := by
    rw [slopeD]
    field_simp [cn,dn]
    linear_combination 64*pol
  change divisibleY (m^2-(a:ℚ)/c-89/64) (m*((a:ℚ)/c-(m^2-(a:ℚ)/c-89/64))-8*b/c)
  rw [xx]
  refine ⟨U*c*D,(B*c-4096*b)*K-b*D^3,c*D^3,odd.mul (od.pow),?_,?_⟩
  · push_cast
    field_simp [cn,dn]
  · have diff : (a:ℚ)/c-(U:ℚ)/(D:ℚ)^2=64*(K:ℚ)/(c*(D:ℚ)^2) := by
      field_simp [cn,dn]
      linear_combination del
    rw [diff,slopeD]
    push_cast
    field_simp [cn,dn]
    ring

#print axioms chord_preserves
end
end CunninghamChain.JonesCubicCurve
