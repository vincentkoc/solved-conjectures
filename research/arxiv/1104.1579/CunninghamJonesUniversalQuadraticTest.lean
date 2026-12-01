import CunninghamJonesQuadraticResidueClasses
import CunninghamJonesLinearFactors

/-! The finite remainder test applies uniformly in the parameter of Jones's conjecture. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial Finset

theorem parameter_relation {t : ℕ} (odd : Odd t) :
    3*jonesConstant t=2*(2^t+1) := by
  have dv : 3∣2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have e := Nat.div_mul_cancel dv
  unfold jonesConstant
  omega

theorem parameter_four {t : ℕ} (pos : 0<t) (odd : Odd t) : jonesConstant t%4=2 := by
  have rel := parameter_relation odd
  obtain ⟨k,hk⟩ := dvd_pow_self 2 (by omega : t≠0)
  omega

theorem parameter_five {t : ℕ} (odd : Odd t) : (jonesConstant t:ZMod 5)=1 ∨ (jonesConstant t:ZMod 5)=2 := by
  have rel := congrArg (fun x : ℕ => (x:ZMod 5)) (parameter_relation odd)
  push_cast at rel
  have cl : ∀ w : ZMod 5,3*w=2*(2+1) ∨ 3*w=2*(3+1) → w=1 ∨ w=2 := by decide
  apply cl
  obtain ⟨k,rfl⟩ := odd
  rcases Nat.even_or_odd k with ⟨a,e⟩|⟨a,e⟩
  · left
    rw [show 2*k+1=4*a+1 by omega,pow_add,pow_mul,show (2:ZMod 5)^4=1 by decide] at rel
    simpa [show 2*k+1=4*a+1 by omega] using rel
  · right
    rw [show 2*k+1=4*a+3 by omega,pow_add,pow_mul,show (2:ZMod 5)^4=1 by decide] at rel
    simpa [show 2*k+1=4*a+3 by omega,show (2:ZMod 5)^3=3 by decide] using rel

theorem jones_no_quadratic {t q : ℕ} (odd : Odd t) (good : goodResidue q)
    {A : ℤ[X]} (mon : A.Monic) (dv : A∣jonesSumPolynomial (jonesConstant t) (2*q)) :
    A.natDegree≠2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro two
  let f := Int.castRingHom (ZMod 5)
  have mapped := Polynomial.map_dvd f dv
  have eq : (jonesSumPolynomial (jonesConstant t) (2*q)).map f =
      C (jonesConstant t:ZMod 5)+X*(∑ i ∈ range (2*q),(X:(ZMod 5)[X])^i) := by
    simp only [f,jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
    rw [Finset.mul_sum]
    simp only [pow_succ']
  rw [eq] at mapped
  have fail := quadratic_divisor_pair (mon.map f) ((mon.natDegree_map f).trans two) mapped
  exact no_quadratic_pair good (parameter_five odd) _ _ fail

#print axioms jones_no_quadratic
end CunninghamChain.JonesDegreeTests
