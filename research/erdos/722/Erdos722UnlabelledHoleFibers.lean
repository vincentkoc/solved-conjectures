import Erdos722NormalizedHoleRigidity

/-! Recover the missing point from each unlabelled quadruple-system fiber. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K]

/-- A permutation sends each family of blocks onto some family. No action
on the indices of the families is specified. -/
def permutesFamilies (u : Equiv.Perm (OnePoint K)) : Prop :=
  ∀ t, ∃ s, ∀ B, centered s (B.map u.toEmbedding) ↔ centered t B

theorem punctured_support [Fintype K] [CharP K 2] (hq : 3 ≤ Fintype.card K)
    {t x : OnePoint K} : (∃ B, centered t B ∧ x ∈ B) ↔ x ≠ t := by
  classical
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨B,hB,hx⟩ rfl
    exact center_omitted hB hx
  · obtain ⟨g,hg⟩ := chart_exists t
    let e := (punctureChart g hg).symm
    let i := e.symm ⟨x,hx⟩
    obtain ⟨S,his,h3⟩ := exists_superset_card_eq (s := {i}) (by simp : ({i} : Finset K).card ≤ 3) hq
    obtain ⟨B,⟨hB,hsB⟩,_⟩ := (hole_isBlockDesign e).2 S h3
    refine ⟨B.map (punctureLabel e),(mem_holeFamily e B).mp hB,mem_map.mpr ⟨i, hsB (his (mem_singleton_self _)),?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

theorem unlabelled_iff [Fintype K] [CharP K 2] (hq : 3 ≤ Fintype.card K)
    (u : Equiv.Perm (OnePoint K)) : permutesFamilies u ↔ preservesHoles u := by
  refine ⟨?_, fun h t ↦ ⟨u t,h t⟩⟩
  intro hf t
  obtain ⟨s,hs⟩ := hf t
  have fix : s = u t := by
    by_contra hn
    have ht : u.symm s ≠ t := fun h ↦ hn (by simpa only [Equiv.apply_symm_apply] using congrArg u h)
    obtain ⟨B,hB,hx⟩ := (punctured_support hq).mpr ht
    apply center_omitted ((hs B).mpr hB)
    exact mem_map.mpr ⟨u.symm s,hx,u.apply_symm_apply s⟩
  exact fix ▸ hs

/-- On a finite binary line of order at least four the entire automorphism
group of the unlabelled family partition is PΓL(2,K). -/
theorem unlabelled_aut_iff [Fintype K] [CharP K 2] (hq : 3 ≤ Fintype.card K)
    (u : Equiv.Perm (OnePoint K)) : permutesFamilies u ↔
    ∃ (g : GL (Fin 2) K) (e : K ≃+* K), ∀ x, u x = g • fieldLift e x :=
  (unlabelled_iff hq u).trans (automorphism_iff finite_squares u)

#print axioms punctured_support
#print axioms unlabelled_iff
#print axioms unlabelled_aut_iff
end Erdos722.HoleGeometry
