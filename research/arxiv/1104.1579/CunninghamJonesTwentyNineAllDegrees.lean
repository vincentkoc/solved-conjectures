import CunninghamJonesTwentyNineConstants
import CunninghamJonesTwentyNineReflection
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-! Jones's polynomial at parameter 29 has exactly one reducible positive degree. -/
namespace CunninghamChain
open Finset Polynomial JonesCompositeReflection JonesEndpointSearch
open scoped Polynomial

theorem jones_twenty_nine_all_degrees (j : ℕ) (hj : 0<j) :
    Irreducible ((jonesSumPolynomial 357913942 j).map (Int.castRingHom ℚ)) ↔ j≠29 :=
  classify (t:=29) (by decide) (by decide) parameter_twenty_nine_certificate
    force_two_twenty_nine j hj

#print axioms jones_twenty_nine_all_degrees
/-- When 2 is primitive modulo the prime parameter, the prescribed exceptional polynomial
has just its linear factor and a monic irreducible cofactor of degree one less. -/
theorem jones_exceptional_cofactor {t : ℕ} (ht : 3 ≤ t) (hp : t.Prime)
    (ord : orderOf (2 : ZMod t) = t-1) :
    ∃ B : ℤ[X], B.Monic ∧ B.natDegree=t-1 ∧
      jonesSumPolynomial (jonesConstant t) t = (X-C (-2))*B ∧
      Irreducible (B.map (Int.castRingHom ℚ)) := by
  let m := jonesConstant t
  let L : ℤ[X] := X-C (-2)
  have odd := hp.odd_of_ne_two (by omega)
  have root := (jones_rational_root_iff t t ht odd (by omega) (by nlinarith) (-2)).mpr ⟨rfl,rfl⟩
  have rootZ : (jonesSumPolynomial m t).IsRoot (-2:ℤ) := by
    apply Polynomial.IsRoot.of_map (f:=Int.castRingHom ℚ) _ Int.cast_injective
    simpa only [map_neg,map_ofNat] using root
  obtain ⟨B,eq⟩ := dvd_iff_isRoot.mpr rootZ
  have ml : L.Monic := monic_X_sub_C _
  have e : L*B=jonesSumPolynomial m t := eq.symm
  have mb := ml.of_mul_monic_left (e ▸ (jonesSumPolynomial_shape m t).2 (by omega))
  have degree := congrArg natDegree e
  rw [ml.natDegree_mul mb,show L.natDegree=1 from natDegree_X_sub_C _,(jonesSumPolynomial_shape _ _).1] at degree
  refine ⟨B,mb,by omega,eq,?_⟩
  let f := Int.castRingHom (ZMod 2)
  have two : (m:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_right ..)
  have modp : (jonesSumPolynomial m t).map f = (∑ i∈range t,(X:(ZMod 2)[X])^i)*X := by
    rw [jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum]
    simp only [Polynomial.map_pow,map_X,map_natCast,two,C_0,zero_add]
    simp only [pow_succ,Finset.sum_mul]
  have hL : L.map f = X := by
    rw [show L.map f = X-C (f (-2)) by simp only [L,Polynomial.map_sub,map_X,map_C],show f (-2) = 0 by decide,C_0,sub_zero]
  have fac := congrArg (Polynomial.map f) e
  rw [Polynomial.map_mul,hL,modp,mul_comm (∑ _i∈_,_)] at fac
  have : Fact t.Prime := ⟨hp⟩
  have rc : B.map f=cyclotomic t (ZMod 2) := by
    rw [cyclotomic_prime]
    exact mul_left_cancel₀ X_ne_zero fac
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mb.isPrimitive).mp
  apply mb.irreducible_of_irreducible_map f
  rw [rc]
  have cp := odd.coprime_two_left
  apply irreducible_of_dvd_cyclotomic_of_natDegree (p:=2) (f:=1) (by simp) cp (dvd_refl _)
  rw [natDegree_cyclotomic, Nat.totient_prime hp]
  simpa [←orderOf_units] using ord.symm

/-- At the unique reducible degree for parameter 29, the remaining factor has degree 28. -/
theorem jones_twenty_nine_exceptional_factors :
    ∃ B : ℤ[X], B.Monic ∧ B.natDegree=28 ∧
      jonesSumPolynomial 357913942 29 = (X-C (-2))*B ∧
      Irreducible (B.map (Int.castRingHom ℚ)) := by
  apply jones_exceptional_cofactor (t:=29) (by decide) (by decide)
  change orderOf (2 : ZMod 29) = 28
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
  rw [show (28:ℕ).primeFactors={2,7} by decide +kernel] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl <;> decide +kernel

#print axioms jones_twenty_nine_exceptional_factors
#print axioms jones_exceptional_cofactor
end CunninghamChain
