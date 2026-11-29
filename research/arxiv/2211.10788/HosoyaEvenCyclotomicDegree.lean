import HosoyaEvenRadicalDegree
import HosoyaEvenSquareClassCriterion
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! A rational cyclotomic realization of the mixed even-level fields. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open Polynomial HosoyaRadicalClasses
noncomputable section

theorem golden_embedding {E : Type*} [Field E] [Algebra ℚ E] {n : ℕ} (hn : 0<n)
    (dv : 5∣n) {ζ : E} (prim : IsPrimitiveRoot ζ n) : Nonempty (Golden →ₐ[ℚ] E) := by
  obtain ⟨u,hu⟩ := primitive_at_divisor hn dv prim
  let t := 1+u+u^4
  have geom := hu.geom_sum_eq_zero (by decide : 1<5)
  norm_num [Finset.sum_range_succ] at geom
  have quad : t*t=1+t := by
    dsimp [t]
    linear_combination (u^4-u^3+2*u-1)*geom
  exact ⟨QuadraticAlgebra.lift ⟨t,by simpa using quad⟩⟩

/-- Over the rational cyclotomic field at n=2m divisible by 220, the relative
degree is m², and the absolute degree is φ(n)m², for either golden embedding. -/
theorem cyclotomic_mixed_degree {m : ℕ} (hm : 0<m) (dv : 220∣2*m) :
    let E := CyclotomicField (2*m) ℚ
    Nonempty (Golden →ₐ[ℚ] E) ∧ ∀ ι : Golden →ₐ[ℚ] E,
      let L := ((X^(2*m)-C (ι A))*(X^(2*m)-C (ι B))).SplittingField
      Module.finrank E L=m^2 ∧ Module.finrank ℚ L=(2*m).totient*m^2 := by
  let n := 2*m
  let E := CyclotomicField n ℚ
  have hn : 0<n := by dsimp [n];omega
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  let : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {n} ℚ E
  let : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E (Set.mem_singleton n) hn.ne'
  refine ⟨golden_embedding hn (dvd_trans (by decide : 5∣220) dv) hζ,?_⟩
  intro ι
  let : Algebra Golden E := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ Golden E := IsScalarTower.of_algebraMap_eq (fun q => (ι.commutes q).symm)
  let L := (pairPolynomial E n).SplittingField
  have rel : Module.finrank E L=m^2 := degree_at_44 hm hζ (dvd_trans (by decide : 44∣220) dv)
  change Module.finrank E L=m^2 ∧ Module.finrank ℚ L=n.totient*m^2
  refine ⟨rel,?_⟩
  rw [←Module.finrank_mul_finrank ℚ E L,rel,IsCyclotomicExtension.finrank E (cyclotomic.irreducible_rat hn)]

#print axioms golden_embedding
#print axioms cyclotomic_mixed_degree
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
