import FormalConjectures.Arxiv.«2504.17644».Margulis

/-! Positive diagonal rescalings equilibrate any strictly positive majorant. -/

open Finset Matrix
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

theorem balance {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ (d : ι → ℝ) (r : ℝ), (∀ i, 0 < d i) ∧ ∏ i, d i = 1 ∧
      (∀ i, d i * a i = r) ∧ 0 < r ∧ r ^ Fintype.card ι = ∏ i, a i := by
  let p := ∏ i, a i
  have hp : 0 < p := Finset.prod_pos (fun i _ => ha i)
  let r := p ^ ((Fintype.card ι : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hrn : r ^ Fintype.card ι = p :=
    Real.rpow_inv_natCast_pow hp.le (Fintype.card_ne_zero)
  refine ⟨fun i => r / a i,r,fun i => div_pos hr (ha i),?_,?_,hr,hrn⟩
  · rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const,Finset.card_univ,hrn]
    exact div_self hp.ne'
  · exact fun i => div_mul_cancel₀ _ (ha i).ne'

theorem diagonal_member {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (prod : ∏ i, d i = 1) :
    ∃ g : Matrix.SpecialLinearGroup.diagonalSubgroup ι ℝ,
      (g.val : Matrix ι ι ℝ) = Matrix.diagonal d := by
  let g : SpecialLinearGroup ι ℝ := ⟨diagonal d, by rw [det_diagonal,prod]⟩
  have mem : g ∈ SpecialLinearGroup.diagonalSubgroup ι ℝ := by
    refine ⟨fun i => Units.mk0 (d i) (hd i).ne',Subgroup.mem_top _,?_⟩
    apply Units.ext
    rfl
  exact ⟨⟨g,mem⟩,rfl⟩

#print axioms Margulis.ProductMinimum.balance
#print axioms Margulis.ProductMinimum.diagonal_member

end Margulis.ProductMinimum
