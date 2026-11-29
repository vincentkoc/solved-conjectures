import Green33SparsePatternUnions
import Green33PolynomialBlockCounts

/-! A fixed irrational polynomial model has zero upper Banach density
of indices at which its distance to the integers vanishes. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33PolynomialBudgets
open scoped Classical Topology

theorem irrational_pattern_sparse (P:ℤ[X]) (degree:0<P.natDegree) (T U:ℂ) (rat:¬∃ q:ℚ,T=q)
    (E:ℕ→Prop) (accurate:∀ δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,E n → closeValue P T U δ n) : Sparse E := by
  apply sparse_of_late_blocks E P.natDegree
  intro L
  obtain ⟨δ,pos,bound⟩:=irrational_blocks P degree T U rat L
  obtain ⟨N,small⟩:=eventually_atTop.mp (accurate δ pos)
  filter_upwards [eventually_ge_atTop N] with b late
  apply le_trans _ (bound b)
  apply card_le_card
  intro i hi
  obtain ⟨idx,hit⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨idx,small (b+i) (by omega) hit⟩

#print axioms irrational_pattern_sparse
end Green33PolynomialRigidity
