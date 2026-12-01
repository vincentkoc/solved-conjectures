import Erdos722PencilInducedLines

/-! Completing an affine line permutation at infinity gives exactly the
stabilizer of infinity preserving its subline pencil. -/
namespace Erdos722.SublinePencils
open OnePoint Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem two_affine_points (E : Subfield K) [Fintype E] {B : Finset (OnePoint K)}
    (hb : B∈design E) (bi : ∞∈B) :
    ∃ x y : K,(↑x : OnePoint K)∈B ∧ (↑y : OnePoint K)∈B ∧ x≠y := by
  classical
  have card := (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))).1 B hb
  have hh : 1<(B.erase ∞).card := by
    rw [card_erase_of_mem bi,card]
    simpa using (Fintype.one_lt_card (α:=E))
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp hh
  obtain ⟨np,hp⟩ := mem_erase.mp hp
  obtain ⟨nq,hq⟩ := mem_erase.mp hq
  cases p with
  | infty => exact (np rfl).elim
  | coe x =>
    cases q with
    | infty => exact (nq rfl).elim
    | coe y => exact ⟨x,y,hp,hq,fun eq ↦ ne (congrArg OnePoint.some eq)⟩

theorem lines_complete (E : Subfield K) [Fintype E] (f : Equiv.Perm K) (hf : preservesLines E f) :
    sendsPencil E f.optionCongr ∞ := by
  classical
  let u : Equiv.Perm (OnePoint K) := f.optionCongr
  intro B hB bi
  obtain ⟨x,y,bx,by',ne⟩ := two_affine_points E hB bi
  obtain ⟨A,hA,ai,am⟩ := affine_block E ne
  obtain ⟨C,hC,ci,cm⟩ := affine_block E (f.injective.ne ne)
  have eb := pencil_unique E ne hB hA bi bx by' ai
    ((am x).mpr ⟨0,by simp⟩) ((am y).mpr ⟨1,by simp⟩)
  suffices eq : B.map u.toEmbedding=C from eq.symm ▸ hC
  subst B
  ext p
  obtain ⟨p,rfl⟩ := u.surjective p
  refine (mem_map' u.toEmbedding).trans ?_
  cases p with
  | infty => exact iff_of_true ai ci
  | coe z => exact (am z).trans ((hf x y z).trans (cm (f z)).symm)

theorem lift_iff_lines (E : Subfield K) [Fintype E] (f : Equiv.Perm K) :
    sendsPencil E f.optionCongr ∞ ↔ preservesLines E f :=
  ⟨fun h ↦ by
    have hm := pencil_induces_lines E (u:=f.optionCongr) rfl h
    have eq : affinePart f.optionCongr rfl=f := Equiv.ext fun x ↦
      coe_eq_coe.mp (affinePart_apply f.optionCongr rfl x).symm
    rwa [eq] at hm,lines_complete E f⟩

#print axioms two_affine_points
#print axioms lines_complete
#print axioms lift_iff_lines
end Erdos722.SublinePencils
