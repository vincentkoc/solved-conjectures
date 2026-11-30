import CunninghamJonesDivisorSaturation

/-! Canonical root fields for every monic irreducible rational factor of a finite Jones polynomial. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial NumberField
open scoped NumberField Polynomial
noncomputable section

def globalIntegerRoot (F : ℤ[X]) (fm : F.Monic) [Fact (Irreducible (F.map (Int.castRingHom ℚ)))] :
    𝓞 (AdjoinRoot (F.map (Int.castRingHom ℚ))) :=
  ⟨AdjoinRoot.root _,F,fm,by
    change aeval (AdjoinRoot.root (F.map (Int.castRingHom ℚ))) F=0
    rw [←aeval_map_algebraMap (A:=ℚ)]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self⟩

theorem integer_root_minpoly (F : ℤ[X]) (fm : F.Monic) [Fact (Irreducible (F.map (Int.castRingHom ℚ)))] :
    minpoly ℤ (globalIntegerRoot F fm)=F := by
  let θ := globalIntegerRoot F fm
  let K := AdjoinRoot (F.map (Int.castRingHom ℚ))
  have transfer := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
  have rr := AdjoinRoot.minpoly_powerBasis_gen_of_monic (fm.map (Int.castRingHom ℚ))
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  exact transfer.symm.trans rr

theorem factor_root_exponent_odd {a j : ℕ} (jp : 0<j) {F : ℤ[X]} (fm : F.Monic)
    (div : F∣jonesSumPolynomial (4*a+2) j) [Fact (Irreducible (F.map (Int.castRingHom ℚ)))] :
    ¬2∣RingOfIntegers.exponent (globalIntegerRoot F fm) := by
  let pb := AdjoinRoot.powerBasis (fm.map (Int.castRingHom ℚ)).ne_zero
  apply divisor_exponent_odd pb (globalIntegerRoot F fm) rfl jp
  rwa [integer_root_minpoly]

#print axioms integer_root_minpoly
#print axioms factor_root_exponent_odd
end
end CunninghamChain.JonesFactorCounting
