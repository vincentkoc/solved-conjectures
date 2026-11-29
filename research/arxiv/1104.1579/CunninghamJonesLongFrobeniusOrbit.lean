import CunninghamJonesFactorAtOne
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-! A long Frobenius orbit modulo a prime divisor of the parameter bounds one factor degree. -/
namespace CunninghamChain.JonesAuxiliary
open Finset Polynomial
open scoped Polynomial

theorem small_factor_of_order {p m j : ℕ} [hp : Fact p.Prime]
    (hm : p ∣ m) (hj : 1 < j) (hc : p.Coprime j) {A B : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic) (hab : A*B=jonesSumPolynomial m j) :
    min A.natDegree B.natDegree + orderOf (p : ZMod j) ≤ j := by
  classical
  let K := ZMod p
  let f := Int.castRingHom K
  let Cj := cyclotomic j K
  have hC : ¬ IsUnit Cj := not_isUnit_of_natDegree_pos _ (by
    rw [show Cj.natDegree=j.totient from natDegree_cyclotomic j K]
    exact Nat.totient_pos.mpr (by omega))
  obtain ⟨F,hF,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hC (cyclotomic_ne_zero j K)
  have degF : F.natDegree = orderOf (p : ZMod j) := by
    have h := natDegree_of_dvd_cyclotomic_of_irreducible (p:=p) (f:=1)
      (K:=K) (by simp [K]) hc hdiv hF
    simpa [←orderOf_units] using h
  have hm' : (m:K)=0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
  have modp : (jonesSumPolynomial m j).map f = (∑ i∈range j,(X:K[X])^i)*X := by
    rw [jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum]
    simp only [Polynomial.map_pow,map_X,map_natCast,hm',C_0,zero_add]
    simp only [pow_succ,Finset.sum_mul]
  have hdvd : Cj ∣ (jonesSumPolynomial m j).map f := by
    rw [modp]
    exact dvd_mul_of_dvd_left (cyclotomic_dvd_geom_sum_of_dvd K (dvd_refl j) (by omega)) _
  have big : F ∣ A.map f * B.map f := by simpa only [←Polynomial.map_mul,hab] using hdiv.trans hdvd
  have total : A.natDegree+B.natDegree=j := by
    simpa only [ha.natDegree_mul hb,(jonesSumPolynomial_shape m j).1] using congrArg natDegree hab
  rcases hF.prime.dvd_mul.mp big with h | h
  · have e := natDegree_le_of_dvd h (ha.map f).ne_zero
    rw [ha.natDegree_map,degF] at e
    omega
  · have e := natDegree_le_of_dvd h (hb.map f).ne_zero
    rw [hb.natDegree_map,degF] at e
    omega

#print axioms small_factor_of_order
end CunninghamChain.JonesAuxiliary
