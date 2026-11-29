import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Abelian

/-! Odd power roots over a real field descend from finite abelian extensions. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses
open scoped ComplexConjugate IsMulCommutative

/-- If an element of a real field has an odd nth root in a finite abelian extension,
it already has an nth root in the base field. Both fields use compatible complex embeddings. -/
theorem odd_power_descent (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra F ℝ] [Algebra F ℂ] [IsScalarTower F ℝ ℂ]
    [Algebra E ℂ] [IsScalarTower F E ℂ] [FiniteDimensional F E] [IsAbelianGalois F E]
    {a : F} {n : ℕ} (odd : Odd n) (root : ∃ z : E, z^n=algebraMap F E a) :
    ∃ b : F, b^n=a := by
  obtain ⟨z,pow⟩ := root
  by_cases zero : a=0
  · exact ⟨0,by rw [zero,zero_pow odd.pos.ne']⟩
  let f := algebraMap E ℂ
  let c := (Complex.conjAe.restrictScalars F).restrictNormal E
  have compat (x : E) : f (c x)=conj (f x) :=
    (Complex.conjAe.restrictScalars F).restrictNormal_commutes E x
  have invol (x : E) : c (c x)=x := f.injective (by rw [compat,compat]; simp)
  let y := z*c z
  have real_y : c y=y := by simp [y,map_mul,invol,mul_comm]
  have yp : y^n=algebraMap F E (a^2) := by
    rw [show y=z*c z from rfl,mul_pow,←map_pow,pow,c.commutes,map_pow,sq]
  have fixes (g : Gal(E/F)) : g y=y := by
    have cy : c (g y)=g y := by
      rw [←AlgEquiv.mul_apply c g,mul_comm c g,AlgEquiv.mul_apply,real_y]
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp ((compat _).symm.trans (congrArg f cy))
    obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp ((compat _).symm.trans (congrArg f real_y))
    have gp : (g y)^n=y^n := by rw [←map_pow,yp,g.commutes]
    have hrt := congrArg f gp
    simp only [map_pow,hr,ht,←Complex.ofReal_pow] at hrt
    exact f.injective (hr.trans ((congrArg Complex.ofReal (odd.pow_inj.mp
      (Complex.ofReal_injective hrt))).trans ht.symm))
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr fixes)
  have bp : b^n=a^2 := (algebraMap F E).injective (by rw [map_pow,hb,yp])
  obtain ⟨k,rfl⟩ := odd
  refine ⟨b^(k+1)/a,?_⟩
  rw [div_pow,←pow_mul,mul_comm (k+1),pow_mul,bp,←pow_mul,
    show 2*(k+1)=(2*k+1)+1 by omega,pow_succ]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ zero)

#print axioms odd_power_descent

/-- Compatible embeddings can be chosen from any real embedding of the base field. -/
theorem odd_power_descent_of_real {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E] (ι : F →+* ℝ)
    {a : F} {n : ℕ} (odd : Odd n) (root : ∃ z : E, z^n=algebraMap F E a) :
    ∃ b : F, b^n=a := by
  let : Algebra F ℝ := ι.toAlgebra
  let : Algebra F ℂ := ((algebraMap ℝ ℂ).comp ι).toAlgebra
  let : IsScalarTower F ℝ ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let embed : E →ₐ[F] ℂ := IsAlgClosed.lift
  let : Algebra E ℂ := embed.toRingHom.toAlgebra
  let : IsScalarTower F E ℂ := IsScalarTower.of_algebraMap_eq (fun x => (embed.commutes x).symm)
  exact odd_power_descent F E odd root

#print axioms odd_power_descent_of_real
end Arxiv.«2211.10788».HosoyaRadicalClasses
