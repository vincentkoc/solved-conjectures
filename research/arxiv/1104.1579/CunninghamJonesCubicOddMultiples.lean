import CunninghamJonesCubicOrbit
import CunninghamJonesCubicOddChord
import CunninghamJonesCubicTwoDescent

/-! Odd multiples of an integral point whose ordinate is divisible by eight. -/
namespace CunninghamChain.JonesCubicCurve
open WeierstrassCurve.Affine
noncomputable section

def nearInfinity (T : curve.Point) : Prop :=
  ∃ A B s : ℤ, Odd A ∧ s≠0 ∧ ∃ h : curve.Nonsingular ((A:ℚ)/(8*s)^2) ((B:ℚ)/(8*s)^3),
    T=.some _ _ h

private theorem distinct_x {x y : ℚ} (hit : divisibleY x y) (A s : ℤ) (oddA : Odd A) (ns : s≠0) :
    x≠(A:ℚ)/(8*s)^2 := by
  obtain ⟨a,b,c,oc,rfl,_⟩ := hit
  have cn : (c:ℚ)≠0 := by exact_mod_cast (show c≠0 by obtain ⟨k,hk⟩ := oc; omega)
  have sn : (s:ℚ)≠0 := by exact_mod_cast ns
  intro eq
  have other : (8*(s:ℚ))^2≠0 := pow_ne_zero _ (mul_ne_zero (by norm_num) sn)
  have el : a*(8*s)^2=A*c := by exact_mod_cast (div_eq_div_iff cn other).mp eq
  have ev : Even (a*(8*s)^2) := (show Even ((8*s)^2) from ⟨32*s^2,by ring⟩).mul_left _
  obtain ⟨i,hi⟩ := oddA.mul oc
  obtain ⟨j,hj⟩ := ev
  omega

theorem gate_add_near {Q T : curve.Point} (hit : gate Q) (near : nearInfinity T) : gate (Q+T) := by
  obtain ⟨A,B,s,oddA,ns,hT,rfl⟩ := near
  cases Q with
  | zero => exact False.elim hit
  | some x y hQ =>
    change divisibleY x y at hit
    have ne := distinct_x hit A s oddA ns
    have on {z w : ℚ} (h : curve.Nonsingular z w) : w^2=z^3+6*z-11 := by
      simpa [curve,sub_eq_add_neg] using (curve.equation_iff ..).mp h.1
    have eq := on hT
    have sn : (s:ℚ)≠0 := by exact_mod_cast ns
    have v : B^2=A^3+6*A*(8*s)^4-11*(8*s)^6 := by
      have rat : (B:ℚ)^2=(A:ℚ)^3+6*A*(8*(s:ℚ))^4-11*(8*(s:ℚ))^6 := by
        field_simp [sn] at eq
        linear_combination eq
      exact_mod_cast rat
    rw [Point.add_of_X_ne ne]
    change divisibleY (curve.addX x _ (curve.slope x _ y _)) _
    rw [slope_of_X_ne ne]
    have slope : (y-(B:ℚ)/(8*s)^3)/(x-(A:ℚ)/(8*s)^2)=((B:ℚ)/(8*s)^3-y)/((A:ℚ)/(8*s)^2-x) := by
      rw [←neg_div_neg_eq,neg_sub,neg_sub]
    simp only [slope,addX,addY,negAddY,negY,curve,zero_mul,add_zero,sub_zero]
    convert general_chord (on hQ) hit A B s oddA ns v using 1
    ring

private theorem near_of_coords {x y : ℚ} (h : curve.Nonsingular x y)
    (A B s : ℤ) (oa : Odd A) (ns : s≠0) (hx : x=(A:ℚ)/(8*s)^2) (hy : y=(B:ℚ)/(8*s)^3) :
    nearInfinity (.some x y h) := by
  subst x;subst y
  exact ⟨A,B,s,oa,ns,h,rfl⟩

theorem double_near_of_gate {Q : curve.Point} (hit : gate Q) : nearInfinity (Q+Q) := by
  rcases Q with _|⟨x,y,h⟩
  · exact False.elim hit
  obtain ⟨a,b,c,oc,hx,hy⟩ := hit
  subst x;subst y
  have cn : (c:ℚ)≠0 := by exact_mod_cast (show c≠0 by obtain ⟨j,hj⟩ := oc; omega)
  have tan := tangent_nonzero h
  have bn : b≠0 := by intro z; apply tan; simp [curve,negY,z]
  have br : (b:ℚ)≠0 := by exact_mod_cast bn
  have base : 64*b^2*c=a^3+6*a*c^2-11*c^3 := by
    have eq := (curve.equation_iff ..).mp h.1
    have rat : 64*(b:ℚ)^2*c=(a:ℚ)^3+6*a*c^2-11*c^3 := by
      simp only [curve,zero_mul,add_zero] at eq
      field_simp [cn] at eq
      linear_combination eq
    exact_mod_cast rat
  have oa : Odd a := by
    obtain ⟨i,hi⟩ := oc
    rcases Int.even_or_odd' a with ⟨j,hj|hj⟩
    · exfalso
      have no : ∀ i j b : ZMod 2, 64*b^2*(2*i+1)≠(2*j)^3+6*(2*j)*(2*i+1)^2-11*(2*i+1)^3 := by decide
      apply no i j b
      rw [hi,hj] at base
      exact_mod_cast congrArg (Int.castRingHom (ZMod 2)) base
    · exact ⟨j,hj⟩
  let d := 16*b*c
  let N := 3*a^2+6*c^2
  let U := a*(16*b)^2*c
  let A := N^2-2*U
  let B := N*(U-A)-8*b*(16*b)^3*c^2
  have oddN : Odd N := ((show Odd (3:ℤ) by decide).mul oa.pow).add_even ((by decide : Even (6:ℤ)).mul_right _)
  have oddA : Odd A := (oddN.pow).sub_even (even_two.mul_right _)
  rw [Point.add_self_of_Y_ne tan]
  have slope : curve.slope ((a:ℚ)/c) (a/c) (8*b/c) (8*b/c)=(N:ℚ)/d := by
    rw [slope_of_Y_ne rfl tan]
    simp only [curve,negY,zero_mul,mul_zero,add_zero,sub_zero,N,d,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
    field_simp [cn,br];ring
  have xx : curve.addX ((a:ℚ)/c) (a/c) ((N:ℚ)/d)=(A:ℚ)/(8*((2*b*c:ℤ):ℚ))^2 := by
    unfold A U addX d
    simp only [curve,zero_mul,add_zero,sub_zero]
    push_cast;field_simp [br,cn];ring
  have yy : curve.addY ((a:ℚ)/c) (a/c) (8*b/c) ((N:ℚ)/d)=(B:ℚ)/(8*((2*b*c:ℤ):ℚ))^3 := by
    simp only [addY,negAddY,negY,addX,curve,zero_mul,add_zero,sub_zero]
    unfold B A U d;push_cast;field_simp [br,cn];ring
  apply near_of_coords _ A B (2*b*c) oddA (mul_ne_zero (mul_ne_zero (by decide) bn) (by exact_mod_cast cn))
  · rwa [slope]
  · rwa [slope]

#print axioms gate_add_near
#print axioms double_near_of_gate
end
end CunninghamChain.JonesCubicCurve
