import MargulisCompactDiagonalLifts

/-! Each integral stabilizer orbit contains a representative controlled by the coordinate product. -/

open Matrix Set Finset
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

def productValue {n : ℕ} (g : SL(n,ℝ)) (z : Fin n → ℤ) : ℝ :=
  ∏ i, |(g.val *ᵥ castVec z) i|

private theorem lift_vector {n : ℕ} (g : SL(n,ℝ)) (d e : SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
    (he : (QuotientGroup.mk (d.val * g) : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk (e.val * g))
    (z : Fin n → ℤ) :
    ∃ A : SL(n,ℤ), g * SpecialLinearGroup.map (Int.castRingHom ℝ) A * g⁻¹ ∈ SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ ∧
      d.val.val *ᵥ (g.val *ᵥ castVec (A.val *ᵥ z)) = e.val.val *ᵥ (g.val *ᵥ castVec z) := by
  obtain ⟨A,_,hA⟩ := QuotientGroup.eq.mp he
  refine ⟨A,?_,?_⟩
  · have eq : g * SpecialLinearGroup.map (Int.castRingHom ℝ) A * g⁻¹ = d.val⁻¹ * e.val := by rw [hA]; group
    rw [eq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ d.property) e.property
  · have cast : castVec (A.val *ᵥ z) = (SpecialLinearGroup.map (Int.castRingHom ℝ) A).val *ᵥ castVec z := by
      funext i
      change _ = ((Int.castRingHom ℝ).mapMatrix A.val *ᵥ castVec z) i
      simp [castVec,mulVec,dotProduct]
    rw [cast,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec]
    have rep : (d.val * g) * SpecialLinearGroup.map (Int.castRingHom ℝ) A = e.val * g := by rw [hA,mul_inv_cancel_left]
    have mat := congrArg (fun B : SL(n,ℝ) => B.val) rep
    change (d.val.val * g.val) * _ = e.val.val * g.val at mat
    exact congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B *ᵥ castVec z) mat

theorem short_representatives {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))))
    (closed : IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) :
    ∃ N : ℕ, ∀ z : Fin n → ℤ, z ≠ 0 →
      ∃ (A : SL(n,ℤ)) (r : ℝ), g * SpecialLinearGroup.map (Int.castRingHom ℝ) A * g⁻¹ ∈
        SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ ∧
        productValue g (A.val *ᵥ z) = productValue g z ∧ 0 < r ∧ r ^ n = productValue g z ∧
        ∀ i, |((A.val *ᵥ z) i : ℝ)| ≤ N * r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨N,lifts⟩ := compact_diagonal_lifts g compact closed
  obtain ⟨δ,hδ,gap⟩ := product_gap hn g compact
  refine ⟨N,fun z hz => ?_⟩
  let v := g.val *ᵥ castVec z
  have pv : 0 < ∏ i, |v i| := hδ.trans_le (gap _ hz)
  have pos (i : Fin n) : 0 < |v i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp pv.ne' i (Finset.mem_univ _)))
  obtain ⟨weights,r,hd,det,mult,hr,power⟩ := balance (fun i => |v i|) pos
  obtain ⟨e,diag⟩ := diagonal_member weights hd det
  have small : ‖e.val.val *ᵥ v‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    rw [diag,mulVec_diagonal,Real.norm_eq_abs,abs_mul,abs_of_pos (hd i),mult i]
  obtain ⟨d,he,bd⟩ := lifts e
  obtain ⟨A,stabilizes,vec⟩ := lift_vector g d e he z
  let t := A.val *ᵥ z
  have inv : productValue g t = productValue g z := by
    unfold productValue
    rw [← diagonal_preserves_product (g.val *ᵥ castVec t) d,vec,diagonal_preserves_product]
  refine ⟨A,r,stabilizes,inv,hr,by simpa only [Fintype.card_fin,productValue,v] using power,?_⟩
  intro i
  let h := d.val * g
  have back : (h⁻¹ : SL(n,ℝ)).val *ᵥ (h.val *ᵥ castVec t) = castVec t := by
    have prod : (h⁻¹ : SL(n,ℝ)).val * h.val = 1 := congrArg (fun H : SL(n,ℝ) => H.val) (inv_mul_cancel h)
    rw [mulVec_mulVec,prod,one_mulVec]
  have b := inverse_budget_bound h (h.val *ᵥ castVec t) i
  rw [back] at b
  have equiv : h.val *ᵥ castVec t = e.val.val *ᵥ v := by
    change (d.val.val * g.val) *ᵥ castVec t = _
    rw [← mulVec_mulVec]
    exact vec
  exact b.trans (mul_le_mul bd.le (equiv ▸ small) (norm_nonneg _) (by positivity))

#print axioms Margulis.ProductMinimum.short_representatives

end Margulis.ProductMinimum
