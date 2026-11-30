import CunninghamJonesFiniteWildResidues
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Monic dyadic divisors of an integral polynomial and the product of their integral lifts. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

abbrev LocalPolynomial := ℚ_[2][X]

theorem dyadic_monic_lift {F : DyadicPolynomial} (fm : F.Monic)
    {q : LocalPolynomial} (qm : q.Monic) (qd : q∣F.map embedTwo) :
    ∃ A : DyadicPolynomial, A.map embedTwo=q ∧ A.Monic ∧ A∣F := by
  obtain ⟨A,ha⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[2] fm qd
  rw [qm.leadingCoeff,C_1,mul_one] at ha
  have am := monic_of_injective (f:=embedTwo) (IsFractionRing.injective ℤ_[2] ℚ_[2]) (ha ▸ qm)
  exact ⟨A,ha,am,fm.dvd_of_fraction_map_dvd_fraction_map am (ha ▸ qd)⟩

def integralRepresentative (q : LocalPolynomial) : DyadicPolynomial :=
  if h : ∃ A : DyadicPolynomial, A.map embedTwo=q then h.choose else 0

theorem representative_eq {A : DyadicPolynomial} {q : LocalPolynomial} (h : A.map embedTwo=q) :
    integralRepresentative q=A := by
  have ex : ∃ B : DyadicPolynomial, B.map embedTwo=q := ⟨A,h⟩
  apply Polynomial.map_injective embedTwo (IsFractionRing.injective ℤ_[2] ℚ_[2])
  simpa only [integralRepresentative,dif_pos ex,h] using ex.choose_spec.trans h.symm

theorem integral_member {F : DyadicPolynomial} (fm : F.Monic) {q : LocalPolynomial}
    (mem : q∈normalizedFactors (F.map embedTwo)) :
    (integralRepresentative q).map embedTwo=q ∧ (integralRepresentative q).Monic ∧
      integralRepresentative q∣F := by
  obtain ⟨_,qm,qd⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp mem
  obtain ⟨A,ha,am,ad⟩ := dyadic_monic_lift fm qm qd
  rw [representative_eq ha]
  exact ⟨ha,am,ad⟩

theorem monic_factors_prod {K : Type*} [Field K] [DecidableEq K] {F : K[X]} (fm : F.Monic) :
    (normalizedFactors F).prod=F := by
  simpa only [fm.leadingCoeff,C_1,one_mul] using leadingCoeff_mul_prod_normalizedFactors F

theorem integral_factors_product {F : DyadicPolynomial} (fm : F.Monic) :
    ((normalizedFactors (F.map embedTwo)).map integralRepresentative).prod=F := by
  classical
  let S := normalizedFactors (F.map embedTwo)
  have eq : (S.map integralRepresentative).map (Polynomial.map embedTwo)=S := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr (f:=Polynomial.map embedTwo ∘ integralRepresentative) (g:=id)
      (s:=S) rfl (fun q hq => (integral_member fm hq).1)).trans (Multiset.map_id _)
  apply Polynomial.map_injective embedTwo (IsFractionRing.injective ℤ_[2] ℚ_[2])
  have p := congrArg Multiset.prod eq
  change ((S.map integralRepresentative).map (Polynomial.map embedTwo)).prod=(normalizedFactors (F.map embedTwo)).prod at p
  rw [monic_factors_prod (fm.map embedTwo)] at p
  simpa only [Polynomial.map_multiset_prod] using p

#print axioms integral_factors_product
end
end CunninghamChain.JonesFactorCounting
