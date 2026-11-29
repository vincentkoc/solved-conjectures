import Erdos478OrbitBoundedSpecialization

/-! An explicit factorization over the prime field from representatives of reflected pairs. -/
namespace Erdos478.ReflectedOrbit
open Polynomial Finset
noncomputable section

theorem reduce_pair_factors {S : Type*} [CommRing S] {r p : ℕ} [Fact p.Prime]
    (Q : Ideal S) [Q.IsMaximal] (hp : (p:S)∈Q)
    (f : ℤ[X]) (a : Fin r × Bool → S) (c : ℤ)
    (spl : f.map (Int.castRingHom S)=∏ x,(X-C (a x)))
    (pair : ∀ j,a (j,true)=(c:S)-a (j,false))
    (m : Fin r → ℤ) (lift : ∀ j,a (j,false)-(m j:S)∈Q) :
    f.map (Int.castRingHom (ZMod p))=
      ∏ j,(X-C (m j:ZMod p))*(X-C ((c:ZMod p)-m j)) := by
  classical
  let K := S ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  let ρ := Ideal.Quotient.mk Q
  let ι := ZMod.castHom (dvd_refl p) K
  have first (j) : ρ (a (j,false))=(m j:K) := by
    simpa only [map_sub,map_intCast,sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr (lift j)
  have sec (j) : ρ (a (j,true))=(c:K)-(m j:K) := by rw [pair,map_sub,map_intCast,first]
  apply Polynomial.map_injective ι ι.injective
  have factor := congrArg (Polynomial.map ρ) spl
  rw [Polynomial.map_map,RingHom.ext_int (ρ.comp _) (Int.castRingHom K)] at factor
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C] at factor
  simp only [Polynomial.map_map,RingHom.ext_int (ι.comp _) (Int.castRingHom K),
    Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_sub,map_X,map_sub,map_intCast]
  rw [factor,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j _
  simp [first,sec,mul_comm]

#print axioms reduce_pair_factors
end
end Erdos478.ReflectedOrbit