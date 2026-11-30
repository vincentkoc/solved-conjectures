import CunninghamJonesLimitingDiscriminant
import CunninghamJonesDyadicRadius

/-! The limiting resultant controls factorizations throughout a dyadic neighborhood. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

noncomputable def augmented (t j : ℕ) : ℤ[X] := (X-1)*jonesSumPolynomial (jonesConstant t) j

theorem scaled_form {t j s : ℕ} (h : Odd t) (st : s≤t) :
    let f := Int.castRingHom (ZMod (2^s))
    C 3*(augmented t j).map f=(limitForm j).map f := by
  intro f
  have relation := congrArg (fun n : ℕ => (n : ZMod (2^s))) (JonesDyadic.constant_relation h)
  have zero : (2:ZMod (2^s))^t=0 := by
    rw [← Nat.cast_ofNat (R:=ZMod (2^s)) (n:=2),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow 2 st
  have con : 3*(jonesConstant t : ZMod (2^s))=2 := by simpa [zero] using relation
  have cm := congrArg (C : ZMod (2^s) →+* (ZMod (2^s))[X]) con
  simp only [map_mul] at cm
  unfold augmented
  rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,jones_geometric_map]
  simp [f,limitForm] at cm ⊢
  have three : C (3:ZMod (2^s))=3 := map_ofNat _ 3
  have two : C (2:ZMod (2^s))=2 := map_ofNat _ 2
  rw [three,two] at cm
  rw [three]
  linear_combination (X-1)*cm

private theorem slope_eq (j : ℕ) : (limitForm j).derivative=limitSlope j := by
  simp [limitForm,limitSlope,mul_assoc]

theorem factor_precision {t j s : ℕ} (h : Odd t) (st : s≤t) {A B : ℤ[X]}
    (a : A.Monic) (b : B.Monic) (ap : 0<A.natDegree) (bp : 0<B.natDegree)
    (fac : A*B=augmented t j) (deg : (A*B).natDegree=j+1)
    (good : ¬(2:ℤ)^s∣limitDiscriminant j) : ¬(2:ℤ)^s∣A.resultant B := by
  intro bad
  have div := bad.trans (factor_resultant_dvd a b ap bp)
  have der : (A*B).derivative.natDegree=j := by rw [natDegree_derivative,deg];omega
  rw [deg,der] at div
  let R := ZMod (2^s)
  let f := Int.castRingHom R
  have rz : f ((A*B).resultant (A*B).derivative (j+1) j)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    exact_mod_cast div
  have eq := scaled_form (j:=j) h st
  rw [← fac] at eq
  have ds := congrArg derivative eq
  rw [derivative_C_mul,derivative_map,derivative_map,slope_eq] at ds
  apply good
  have c : f (limitDiscriminant j)=0 := by
    unfold limitDiscriminant
    rw [← resultant_map_map,← eq,← ds,resultant_C_mul_left,resultant_C_mul_right,
      resultant_map_map,rz]
    simp
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c

#print axioms scaled_form
#print axioms factor_precision
end CunninghamChain.JonesFactorCounting
