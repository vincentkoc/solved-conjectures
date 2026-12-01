import CunninghamJonesQuarticDegreeProgressions
import CunninghamJonesQuarticPeriodChecks
import CunninghamJonesCofactorDegreeTest

/-! Modular quartic exclusions settle full degrees of Jones's published conjecture. -/
namespace CunninghamChain.JonesQuarticTest
open Polynomial Finset JonesDegreeTests
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem no_quartic {t n : ℕ} (odd : Odd t) (good : clearAt (n%957600))
    {A : ℤ[X]} (mon : A.Monic) (degree : A.natDegree=4)
    (dv : A ∣ jonesSumPolynomial (jonesConstant t) n) : False := by
  let φ:=Int.castRingHom (ZMod 7)
  let B:=A.map φ
  have mb : B.Monic:=mon.map _
  have db : B.natDegree=4 := (mon.natDegree_map _).trans degree
  have eq : (jonesSumPolynomial (jonesConstant t) n).map φ =
      C (jonesConstant t:ZMod 7)+X*(∑ i ∈ range n,(X:(ZMod 7)[X])^i) := by
    simp only [φ,jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
    rw [Finset.mul_sum]
    simp only [pow_succ']
  have mapped := Polynomial.map_dvd φ dv
  rw [eq] at mapped
  change B ∣ _ at mapped
  have unit : B.coeff 0 ≠ 0 := by
    intro h
    have dvX := (X_dvd_iff.mpr h).trans mapped
    have zero := X_dvd_iff.mp dvX
    simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero] at zero
    rcases parameter_seven odd with e|e|e <;> rw [e] at zero <;> revert zero <;> decide
  have per := periodic_sum_difference mb.ne_zero db.le unit n
  have scaled := dvd_mul_of_dvd_right per X
  have small : B ∣ C (jonesConstant t:ZMod 7)+X*(∑ i ∈ range (n%957600),X^i) := by
    convert dvd_sub mapped scaled using 1; ring
  have bad:=quartic_divisor_remainder mb db small
  exact incompatible odd (good _ _ _ _ (neg_ne_zero.mpr unit)) bad

theorem degree_slice {q t : ℕ} (hp : q.Prime) (oddq : Odd q) (ord : orderOf (2:ZMod q)=q-1)
    (odd : Odd t) (good : clearAt ((4*q)%957600)) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map (Int.castRingHom ℚ)) := by
  apply (irreducible_iff_no_block_divisor (parameter_four odd.pos odd) hp oddq ord 2).mpr
  rintro ⟨A,mon,deg,dv⟩
  exact no_quartic odd good mon deg dv

theorem all_degree_twelve {t : ℕ} (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) 12).map (Int.castRingHom ℚ)) := by
  have ord : orderOf (2:ZMod 3)=2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
    intro p hp dv
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    have pp : p=2 := by have := hp.two_le;omega
    subst p
    decide
  exact degree_slice (q:=3) (by decide) (by decide) ord odd degree_twelve_clear

#print axioms all_degree_twelve
end CunninghamChain.JonesQuarticTest
