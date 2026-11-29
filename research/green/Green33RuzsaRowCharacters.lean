import Green33RuzsaQuadraticSum
import Green33RuzsaSexticBound

/-! Character tests for the two pure sumsets along a mixed Ruzsa row. -/
namespace Green33RuzsaRows
open Finset Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]

noncomputable def firstTail (w v x : ZMod p) : (ZMod p)[X] :=
  X*(C (v+x)-X)^2-C (4*w*x)

noncomputable def firstPoly (w v x : ZMod p) : (ZMod p)[X] := X*firstTail w v x

noncomputable def secondPoly (w v x : ZMod p) : (ZMod p)[X] :=
  (X+C (v-x))^2-C (4*w/x)*X

private theorem simple_zero (T : (ZMod p)[X]) (ht : T.eval 0≠0) :
    (X*T).rootMultiplicity 0=1 := by
  have tn : T≠0 := fun h => ht (by rw [h,eval_zero])
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero tn),rootMultiplicity_eq_zero ht,add_zero]
  simpa using (rootMultiplicity_X_sub_C_self (R:=ZMod p) (x:=0))

private theorem shifted_quadratic (odd : ringChar (ZMod p)≠2) (w v x : ZMod p)
    (wz : w≠0) (xz : x≠0) (good : x^2-v*x+w≠0) :
    (∑ y : ZMod p,quadraticChar (ZMod p) ((secondPoly w v x).eval y))= -1 := by
  have two : (2:ZMod p)≠0 := Ring.two_ne_zero odd
  have four : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero two two
  let D := 4*w*(x^2-v*x+w)/x^2
  have dn : D≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero four wz) good) (pow_ne_zero _ xz)
  let c := v-x-2*w/x
  have eq (y : ZMod p) : (secondPoly w v x).eval y=(y+c)^2-D := by
    simp [secondPoly,c,D]
    field_simp [xz]
    ring
  simp_rw [eq]
  have shift := Equiv.sum_comp (Equiv.addRight c) (fun y : ZMod p => quadraticChar (ZMod p) (y^2-D))
  exact shift.trans (quadratic_sum odd dn)

/-- Uniform square-root estimates for the quartic and sextic tests and the
exact complete sum for the monic quadratic test. -/
theorem row_character_sums (large : 256≤p) (w v x : ZMod p)
    (wz : w≠0) (xz : x≠0) (xv : x≠v) (good : x^2-v*x+w≠0) :
    (|∑ y : ZMod p,quadraticChar (ZMod p) ((firstPoly w v x).eval y)|≤80*(p.sqrt:ℤ)) ∧
    (∑ y : ZMod p,quadraticChar (ZMod p) ((secondPoly w v x).eval y))= -1 ∧
    |∑ y : ZMod p,quadraticChar (ZMod p) ((firstPoly w v x*secondPoly w v x).eval y)|≤80*(p.sqrt:ℤ) := by
  have odd : ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p];omega
  have two : (2:ZMod p)≠0 := Ring.two_ne_zero odd
  have four : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero two two
  have tail : (firstTail w v x).eval 0≠0 := by simp [firstTail,four,wz,xz]
  have q0 : (secondPoly w v x).eval 0≠0 := by simp [secondPoly,sub_ne_zero.mpr xv.symm]
  have d1 : (firstPoly w v x).natDegree≤6 := by unfold firstPoly firstTail;compute_degree;decide
  have d2 : (firstPoly w v x*secondPoly w v x).natDegree≤6 := by
    unfold firstPoly firstTail secondPoly;compute_degree
  refine ⟨sextic_bound large _ d1 0 (simple_zero _ tail),shifted_quadratic odd w v x wz xz good,?_⟩
  apply sextic_bound large _ d2 0
  rw [firstPoly,mul_assoc]
  apply simple_zero
  rw [eval_mul]
  exact mul_ne_zero tail q0

#print axioms row_character_sums
end Green33RuzsaRows
