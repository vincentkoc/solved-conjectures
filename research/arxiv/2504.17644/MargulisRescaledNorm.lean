import MargulisDiagonalBalance

/-! The minimal sup norm under diagonal rescaling is the geometric mean of coordinate moduli. -/

open Filter Finset Matrix
open scoped Topology BigOperators MatrixGroups

namespace Margulis.ProductMinimum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem diagonal_form (g : Matrix.SpecialLinearGroup.diagonalSubgroup ι ℝ) :
    ∃ d : ι → ℝ, (g.val : Matrix ι ι ℝ) = diagonal d ∧ ∏ i, d i = 1 := by
  obtain ⟨v,_,h⟩ := g.property
  let d (i : ι) : ℝ := v i
  have eq : (g.val : Matrix ι ι ℝ) = diagonal d :=
    (congrArg (fun a : GeneralLinearGroup ι ℝ => (a : Matrix ι ι ℝ)) h).symm
  refine ⟨d,eq,?_⟩
  have det := g.val.property
  rwa [eq,det_diagonal] at det

omit [Nonempty ι] in
theorem diagonal_preserves_product (v : ι → ℝ)
    (g : Matrix.SpecialLinearGroup.diagonalSubgroup ι ℝ) :
    ∏ i, |((g.val : Matrix ι ι ℝ) *ᵥ v) i| = ∏ i, |v i| := by
  obtain ⟨d,eq,det⟩ := diagonal_form g
  simp only [eq,mulVec_diagonal,abs_mul,Finset.prod_mul_distrib,← abs_prod,det,abs_one,one_mul]

omit [Nonempty ι] in
theorem product_le_rescaled_norm (v : ι → ℝ)
    (g : Matrix.SpecialLinearGroup.diagonalSubgroup ι ℝ) :
    ∏ i, |v i| ≤ ‖(g.val : Matrix ι ι ℝ) *ᵥ v‖ ^ Fintype.card ι := by
  rw [← diagonal_preserves_product v g,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm ((g.val : Matrix ι ι ℝ) *ᵥ v) i)

theorem rescaled_norm_lower_iff (v : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ g : Matrix.SpecialLinearGroup.diagonalSubgroup ι ℝ, c ≤ ‖(g.val : Matrix ι ι ℝ) *ᵥ v‖) ↔
      c ^ Fintype.card ι ≤ ∏ i, |v i| := by
  constructor
  · intro h
    have approx (t : ℝ) (ht : 0 < t) : c ^ Fintype.card ι ≤ ∏ i, (|v i| + t) := by
      obtain ⟨d,r,hd,det,e,hr,p⟩ := balance (fun i => |v i|+t) (fun i => add_pos_of_nonneg_of_pos (abs_nonneg _) ht)
      obtain ⟨g,eq⟩ := diagonal_member d hd det
      have upper : ‖(g.val : Matrix ι ι ℝ) *ᵥ v‖ ≤ r := by
        rw [eq]
        apply (pi_norm_le_iff_of_nonneg hr.le).mpr
        intro i
        rw [Real.norm_eq_abs,mulVec_diagonal,abs_mul,abs_of_pos (hd i),← e i]
        exact mul_le_mul_of_nonneg_left (by linarith : |v i| ≤ |v i|+t) (hd i).le
      rw [← p]
      exact pow_le_pow_left₀ hc ((h g).trans upper) _
    have cont : Continuous (fun t : ℝ => ∏ i, (|v i|+t)) := by fun_prop
    simpa using ge_of_tendsto (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0) (fun t ht => approx t ht))
  · intro h g
    exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (norm_nonneg _)
      (h.trans (product_le_rescaled_norm v g))

#print axioms Margulis.ProductMinimum.diagonal_preserves_product
#print axioms Margulis.ProductMinimum.product_le_rescaled_norm
#print axioms Margulis.ProductMinimum.rescaled_norm_lower_iff

end Margulis.ProductMinimum
