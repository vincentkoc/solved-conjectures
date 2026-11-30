import MargulisCompactProductGap

/-! Closedness of the diagonal and integral subgroups in the pinned real space. -/

open Matrix Set
open scoped BigOperators MatrixGroups Topology

namespace Margulis.ProductMinimum

theorem mem_diagonal_iff {n : ℕ} (g : SL(n,ℝ)) :
    g ∈ SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ ↔
      ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · rintro ⟨d,_,eq⟩ i j ne
    have mat := congrArg (fun a : GeneralLinearGroup (Fin n) ℝ => (a : Matrix (Fin n) (Fin n) ℝ)) eq
    change diagonal (fun i => (d i:ℝ)) = g.val at mat
    rw [← mat,diagonal_apply_ne _ ne]
  · intro off
    let d (i : Fin n) := g.val i i
    have mat : diagonal d = g.val := by
      ext i j
      by_cases eq : i = j
      · subst j; simp [d]
      · rw [diagonal_apply_ne _ eq,off i j eq]
    have prod : ∏ i, d i = 1 := by rw [← det_diagonal,mat]; exact g.property
    have nz (i : Fin n) : d i ≠ 0 := Finset.prod_ne_zero_iff.mp (prod ▸ one_ne_zero) i (Finset.mem_univ i)
    refine ⟨fun i => Units.mk0 (d i) (nz i),Subgroup.mem_top _,?_⟩
    apply Units.ext
    exact mat

theorem diagonal_closed (n : ℕ) : IsClosed (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ : Set (SL(n,ℝ))) := by
  have eq : (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ : Set (SL(n,ℝ))) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {g : SL(n,ℝ) | g.val i j = 0} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe]
    exact mem_diagonal_iff g
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

theorem integer_subgroup_closed (n : ℕ) : IsClosed (intLattice n : Set (SL(n,ℝ))) := by
  have eq : (intLattice n : Set (SL(n,ℝ))) = Set.range (SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)) := by
    ext x; simp [intLattice]
  rw [eq]
  exact Real.isClosedEmbedding_intCast.specialLinearGroup_map.isClosed_range

#print axioms Margulis.ProductMinimum.diagonal_closed
#print axioms Margulis.ProductMinimum.integer_subgroup_closed

end Margulis.ProductMinimum
