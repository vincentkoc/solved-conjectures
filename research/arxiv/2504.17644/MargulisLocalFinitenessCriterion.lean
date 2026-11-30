import MargulisLocalProductRigidity
import MargulisIntegralEvaluation

/-! A criterion for the original closed-orbit conclusion using the values of the product form. -/

open Matrix Set Finset Filter MvPolynomial
open scoped BigOperators MatrixGroups Topology

namespace Margulis.ProductMinimum

theorem closed_of_locally_finite {n : ℕ} (g : SL(n,ℝ)) (finite : ∀ B : ℝ, (boundedProducts g B).Finite) :
    IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)) := by
  classical
  let D := SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ
  let O := MulAction.orbit D (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)
  apply (QuotientGroup.isQuotientMap_mk (intLattice n)).isClosed_preimage.mp
  rw [← closure_subset_iff_isClosed]
  intro h hh
  obtain ⟨Z,test⟩ := finite_polynomial_tests n n
  have localE : ∀ᶠ b in 𝓝 h, ∀ z ∈ Z, QuotientGroup.mk b ∈ O → signedValue b z = signedValue h z :=
    (Finset.eventually_all Z).mpr fun z _ => near_integral_evaluation g h finite z
  have localD : ∀ᶠ b : SL(n,ℝ) in 𝓝 h, ∀ i, (b * h⁻¹).val i i ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have cf : Continuous (fun b : SL(n,ℝ) => (b * h⁻¹).val i i) := by fun_prop
    apply cf.continuousAt.tendsto.eventually_ne
    simp
  obtain ⟨b,hb,he,diag⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually (localE.and localD)).exists
  have eq : productPolynomial b.val = productPolynomial h.val := test _ _ (product_degree _) (product_degree _)
    (fun z hz => by simpa only [eval_product,signedValue] using he z hz hb)
  let d : D := ⟨b * h⁻¹,relative_diagonal b h diag eq⟩
  have quotientEq : d • (QuotientGroup.mk h : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk b := by
    change QuotientGroup.mk ((b * h⁻¹) * h) = _
    rw [inv_mul_cancel_right]
  obtain ⟨e,he⟩ := hb
  refine ⟨d⁻¹ * e,?_⟩
  change e • (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk b at he
  change (d⁻¹ * e) • (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk h
  rw [mul_smul,he,← quotientEq,inv_smul_smul]

theorem relatively_compact_criterion {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)))) :
    IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)) ↔ ∀ B : ℝ, (boundedProducts g B).Finite :=
  ⟨fun closed => spectrum_locally_finite hn g compact closed,closed_of_locally_finite g⟩

theorem source_type : (type_of% @Margulis.conjecture_1_1) =
    (∀ {n : ℕ}, 3 ≤ n → ∀ x : SL(n,ℝ) ⧸ intLattice n,
      IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ) x)) →
      IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ) x)) := rfl

theorem original_iff : (type_of% @Margulis.conjecture_1_1) ↔
    (∀ {n : ℕ}, 3 ≤ n → ∀ g : SL(n,ℝ),
      IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
        (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) → ∀ B : ℝ, (boundedProducts g B).Finite) := by
  constructor
  · intro original n hn g compact
    exact (relatively_compact_criterion (by omega) g compact).mp (original hn _ compact)
  · intro condition n hn x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    intro compact
    exact closed_of_locally_finite g (condition hn g compact)

#print axioms Margulis.ProductMinimum.closed_of_locally_finite
#print axioms Margulis.ProductMinimum.relatively_compact_criterion
#print axioms Margulis.ProductMinimum.source_type
#print axioms Margulis.ProductMinimum.original_iff

end Margulis.ProductMinimum
