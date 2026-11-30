import MargulisCompactSeparation

/-! Relative compactness in the pinned quotient gives a positive multiplicative minimum. -/

open Matrix Finset Set
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

theorem product_gap {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Fin n → ℤ, z ≠ 0 → δ ≤ ∏ i, |(g.val *ᵥ castVec z) i| := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨c,hc,sep⟩ := compact_separation _ compact
  refine ⟨c ^ n,pow_pos hc n,?_⟩
  intro z hz
  suffices h : ∀ d : SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ,
      c ≤ ‖d.val.val *ᵥ (g.val *ᵥ castVec z)‖ by
    simpa only [Fintype.card_fin] using (rescaled_norm_lower_iff _ hc.le).mp h
  intro d
  have mem : QuotientGroup.mk (d.val * g) ∈ MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n) := ⟨d,rfl⟩
  have h := sep _ (subset_closure mem) z hz
  rw [mulVec_mulVec]
  exact h

theorem no_small_products {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (small : ∀ ε : ℝ, 0 < ε → ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∏ i, |(g.val *ᵥ castVec z) i| < ε) :
    ¬ IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) := by
  intro h
  obtain ⟨δ,hδ,h⟩ := product_gap hn g h
  obtain ⟨z,hz,lt⟩ := small δ hδ
  exact (h z hz).not_gt lt

#print axioms Margulis.ProductMinimum.product_gap
#print axioms Margulis.ProductMinimum.no_small_products

end Margulis.ProductMinimum
