import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Bounding a number field discriminant by small integral elements spanning over the rationals. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Matrix Finset Module NumberField Algebra
open scoped NumberField
noncomputable section
open scoped Classical

theorem det_le_height {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    {C : ℝ} (h : ∀ i j,‖M i j‖≤C) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial*C^(Fintype.card ι) := by
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  have each (σ : Equiv.Perm ι) :
      ‖Equiv.Perm.sign σ • ∏ i,M (σ i) i‖≤C^Fintype.card ι := by
    rw [norm_units_zsmul,norm_prod]
    simpa only [prod_const,card_univ] using prod_le_prod (s:=univ)
      (fun i _ => norm_nonneg (M (σ i) i)) (fun i _ => h (σ i) i)
  simpa [Fintype.card_perm] using sum_le_sum (s:=univ) (fun σ _ => each σ)

theorem discriminant_le_basis {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (bi : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  let B := integralBasis K
  let B' := B.reindex (B.indexEquiv b)
  let M := B'.toMatrix b
  have integral (i j : ι) : IsIntegral ℤ (M i j) := by
    let c : 𝓞 K := ⟨b j,bi j⟩
    change IsIntegral ℤ (B'.repr (algebraMap (𝓞 K) K c) i)
    simp only [B',Basis.repr_reindex_apply,B,integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have mi := IsIntegral.det integral
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp mi
  have tr : Algebra.discr ℚ b=M.det^2*(NumberField.discr K:ℚ) := by
    rw [←B'.toMatrix_map_vecMul b,Algebra.discr_of_matrix_vecMul]
    simp only [B',B,Basis.coe_reindex,Algebra.discr_reindex,NumberField.coe_discr]
    rfl
  have nz := Algebra.discr_not_zero_of_basis ℚ b
  have rn : r≠0 := by
    intro zero
    rw [tr,←hr,zero,map_zero,zero_pow (by decide : 2≠0),zero_mul] at nz
    exact nz rfl
  have size : (1:ℚ) ≤ |(r:ℚ)| := by exact_mod_cast Int.one_le_abs rn
  rw [tr,←hr,abs_mul,abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ size)

theorem integral_basis_height {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (bi : ∀ i,IsIntegral ℤ (b i))
    {C : ℝ} (height : ∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (b i)‖≤C) :
    |(NumberField.discr K : ℝ)| ≤ ((Fintype.card ι).factorial*C^(Fintype.card ι))^2 := by
  classical
  have ecard : Fintype.card ι=Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card]
    exact (Module.finrank_eq_card_basis b).symm
  let e := Fintype.equivOfCardEq ecard
  let M := embeddingsMatrixReindex ℚ ℂ (b : ι → K) e
  have hb := det_le_height M (fun i j => height (e j) i)
  have det := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (b : ι → K) e
  have normEq := congrArg norm det
  change ‖algebraMap ℚ ℂ (Algebra.discr ℚ (b : ι → K))‖=‖M.det^2‖ at normEq
  rw [norm_pow] at normEq
  have cmp : |(NumberField.discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ (b : ι → K))‖ := by
    have rat := discriminant_le_basis b bi
    simpa using (show |((NumberField.discr K : ℚ):ℝ)| ≤ |((Algebra.discr ℚ b : ℚ):ℝ)| by exact_mod_cast rat)
  exact cmp.trans (normEq.le.trans (pow_le_pow_left₀ (norm_nonneg _) hb _))

#print axioms integral_basis_height
#print axioms det_le_height
#print axioms discriminant_le_basis
end
end Arxiv.«2211.10788».CoindexDiscriminants
