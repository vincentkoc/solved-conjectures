import Green74OddExtensionSquareRoots
import Green74SquarefreeQuadraticLabels
import Green74SquareRootCap

/-! One projective square root for each monic squarefree quadratic. -/

namespace Green74QuadraticRootFamily

open Polynomial Module Green74SquareRootCap
open Green74SquarefreeQuadraticLabels

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Distinct normalized quadratic labels give distinct projective points. -/
theorem label_eq {t : F} (ht : 5 ≤ (minpoly K t).natDegree) (two : (2:K) ≠ 0)
    (i j : K × Kˣ) {x y : F} {a b c : K} (an : a ≠ 0)
    (hx : x^2=algebraMap K F a*aeval t (form i.1 i.2))
    (hy : y^2=algebraMap K F b*aeval t (form j.1 j.2)) (eq : x=c • y) : i=j := by
  have pol : C a*form i.1 (i.2:K) = C (c^2*b)*form j.1 (j.2:K) := by
    apply Green74SquarefreeQuadraticFibres.faithful ht
    · rw [natDegree_C_mul an,Green74SquarefreeQuadraticLabels.degree]; decide
    · by_cases e : c^2*b=0
      · simp [e]
      · rw [natDegree_C_mul e,Green74SquarefreeQuadraticLabels.degree]; decide
    · simp only [map_mul,aeval_C,map_pow]
      rw [← hx,eq,Algebra.smul_def,mul_pow,hy]
      ring
  have lead := congrArg leadingCoeff pol
  simp only [leadingCoeff_mul,leadingCoeff_C,(monic _ _).leadingCoeff,mul_one] at lead
  rw [← lead] at pol
  obtain ⟨e₁,e₂⟩ := injective two (mul_left_cancel₀ (C_ne_zero.mpr an) pol)
  exact Prod.ext e₁ (Units.ext e₂)

/-- A degree-five finite extension supplies a family indexed by the full
centre and every nonzero offset. -/
theorem exists_family [Finite F] (dimension : finrank K F=5)
    (t : F) (ht : 5 ≤ (minpoly K t).natDegree) (two : (2:K) ≠ 0) :
    ∃ X : K × Kˣ → F, (∀ i, X i ≠ 0) ∧ (∀ i, Site K t (X i)) ∧
      ∀ i j, i ≠ j → ∀ c : K, X i ≠ c • X j := by
  classical
  have models (i : K × Kˣ) : ∃ x : F, x ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧
      x^2=algebraMap K F c*aeval t (form i.1 (i.2:K)) := by
    apply Green74OddExtensionSquareRoots.representative dimension
    intro eq
    have zero : form i.1 (i.2:K)=0 := Green74SquarefreeQuadraticFibres.faithful ht
      (by rw [Green74SquarefreeQuadraticLabels.degree]; decide) (by simp) (by simpa using eq)
    exact (monic _ _).ne_zero zero
  choose X nz c cn eq using models
  refine ⟨X,nz,fun i => scaled_label (squarefree two _ _ i.2.ne_zero) (Green74SquarefreeQuadraticLabels.degree _ _)
    (cn i) (eq i),?_⟩
  intro i j ne d e
  exact ne (label_eq ht two i j (cn i) (eq i) (eq j) e)

end Green74QuadraticRootFamily

#print axioms Green74QuadraticRootFamily.label_eq
#print axioms Green74QuadraticRootFamily.exists_family
