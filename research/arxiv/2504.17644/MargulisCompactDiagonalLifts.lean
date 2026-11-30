import MargulisClosedDiagonal

/-! Representatives chosen inside the diagonal orbit, with one uniform inverse bound. -/

open Matrix Set
open scoped BigOperators MatrixGroups Topology

namespace Margulis.ProductMinimum

theorem compact_diagonal_lifts {n : ℕ} (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))))
    (closed : IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) :
    ∃ N : ℕ, ∀ e : SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ,
      ∃ d : SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ,
        (QuotientGroup.mk (d.val * g) : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk (e.val * g) ∧
          inverseBudget (d.val * g) < N := by
  let D := SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ
  let x : SL(n,ℝ) ⧸ intLattice n := QuotientGroup.mk g
  let O := MulAction.orbit D x
  let p : O := ⟨x,MulAction.mem_orbit_self _⟩
  let : IsClosed (intLattice n : Set (SL(n,ℝ))) := integer_subgroup_closed n
  let : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → ℝ))
  let : SigmaCompactSpace (SL(n,ℝ)) := SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace
  let : SigmaCompactSpace D := (diagonal_closed n).sigmaCompactSpace
  have co : IsCompact O := by simpa only [closed.closure_eq] using compact
  let : CompactSpace O := isCompact_iff_compactSpace.mp co
  let : ContinuousSMul D O := ⟨(Topology.IsInducing.subtypeVal.continuous_iff).mpr (by
    change Continuous (fun a : D × O => a.1.val • a.2.val)
    exact (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))⟩
  let q (d : D) : O := d • p
  have op : IsOpenMap q := isOpenMap_smul_of_sigmaCompact p
  have sur : Function.Surjective q := fun y => MulAction.exists_smul_eq D p y
  have cf : Continuous (fun d : D => inverseBudget (d.val * g)) := by unfold inverseBudget; fun_prop
  obtain ⟨N,hN⟩ := bounded_lifts q op sur _ cf Set.univ isCompact_univ
  refine ⟨N,fun e => ?_⟩
  obtain ⟨d,eq,h⟩ := hN (q e) (mem_univ _)
  exact ⟨d,congrArg Subtype.val eq,h⟩

#print axioms Margulis.ProductMinimum.compact_diagonal_lifts

end Margulis.ProductMinimum
