import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Abelian

/-! The absolute square of a radical descends to a totally nonnegative
element in a real subfield of a rational abelian extension. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open scoped ComplexConjugate IsMulCommutative

theorem positive_descent {F E : Type*} [Field F] [Field E] [Algebra ℚ F] [Algebra ℚ E]
    [Algebra F E] [IsScalarTower ℚ F E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (ι : F →ₐ[ℚ] ℝ) {a : F} {n : ℕ} (hn : 0<n)
    (root : ∃ z : E,z^n=algebraMap F E a) :
    ∃ b : F,b^n=a^2 ∧ ∀ τ : Gal(F/ℚ), 0≤ι (τ b) := by
  let : Algebra F ℝ := ι.toRingHom.toAlgebra
  let : Algebra F ℂ := ((algebraMap ℝ ℂ).comp ι.toRingHom).toAlgebra
  let : IsScalarTower F ℝ ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  let em : E →ₐ[F] ℂ := IsAlgClosed.lift
  let : Algebra E ℂ := em.toRingHom.toAlgebra
  let : IsScalarTower F E ℂ := IsScalarTower.of_algebraMap_eq (fun x => (em.commutes x).symm)
  let : IsGalois ℚ F := (IsAbelianGalois.tower_bot ℚ F E).toIsGalois
  let : IsGalois F E := (IsAbelianGalois.tower_top ℚ F E).toIsGalois
  let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal E
  have compat (x : E) : em (c x)=conj (em x) :=
    (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes E x
  have base (x : F) : em (algebraMap F E x)=(ι x:ℂ) := em.commutes x
  have cb (x : F) : c (algebraMap F E x)=algebraMap F E x := by
    apply em.injective
    change em (c (algebraMap F E x))=em (algebraMap F E x)
    rw [compat,base,Complex.conj_ofReal]
  obtain ⟨z,hz⟩ := root
  let y := z*c z
  have yp : y^n=algebraMap F E (a^2) := by
    rw [show y=z*c z from rfl,mul_pow,←map_pow,hz,cb,map_pow,sq]
  have abs_square (g : Gal(E/ℚ)) :
      em (g y)=(Complex.normSq (em (g z)):ℂ) := by
    have comm : g (c z)=c (g z) := by
      rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,mul_comm g c]
    rw [show y=z*c z from rfl,map_mul,map_mul,comm,compat,Complex.mul_conj]
  have yre : em y=(Complex.normSq (em z):ℂ) := by simpa using abs_square 1
  have fixes (g : Gal(E/F)) : g y=y := by
    let s := g.restrictScalars ℚ
    have eq := congrArg em (show (g y)^n=y^n by rw [←map_pow,yp,g.commutes])
    have re : em (g y)=(Complex.normSq (em (g z)):ℂ) := abs_square s
    simp only [map_pow,re,yre,←Complex.ofReal_pow] at eq
    have v := (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hn.ne').mp
      (Complex.ofReal_injective eq)
    exact em.injective (re.trans ((congrArg Complex.ofReal v).trans yre.symm))
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr fixes)
  refine ⟨b,(algebraMap F E).injective (by rw [map_pow,hb,yp]),?_⟩
  intro τ
  let g := τ.liftNormal E
  have move : g (algebraMap F E b)=algebraMap F E (τ b) := τ.liftNormal_commutes E b
  have h := abs_square g
  rw [←hb,move,base] at h
  rw [Complex.ofReal_injective h]
  exact Complex.normSq_nonneg _

#print axioms positive_descent
end Arxiv.«2211.10788».HosoyaEvenRadicals
