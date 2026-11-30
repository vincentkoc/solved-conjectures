import Green51HiddenCoordinateConstraints
import Green51HiddenPointTuples

/-! # The binary normal space and the common hyperplane law -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FlatMultiplicityLaw
open scoped Classical

noncomputable def avoiding {d : ℕ} (D : Finset (Cube d)) := (flatFamily d 1).filter fun S => Disjoint D S

abbrev Active {d : ℕ} (D : Finset (Cube d)) (w : Cube d) := {f : normalSpace D w // f≠0}

noncomputable def toCarrier {d : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (f : Active D w) :
    ↥(avoiding D) :=
  ⟨tag w f.val.val,mem_filter.mpr ((normal_iff hw _).mpr ⟨f.val,f.val.property,
    fun e => f.property (Subtype.ext e),rfl⟩)⟩

noncomputable def formEquiv {d : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) :
    Active D w ≃ ↥(avoiding D) := Equiv.ofBijective (toCarrier D hw) (by
  constructor
  · intro f g e
    exact Subtype.ext (Subtype.ext (tag_injective w (congrArg Subtype.val e)))
  · rintro ⟨S,hS⟩
    obtain ⟨f,hf,nz,eq⟩ := (normal_iff hw S).mp (mem_filter.mp hS)
    exact ⟨⟨⟨f,hf⟩,fun e => nz (congrArg Subtype.val e)⟩,Subtype.ext eq⟩)

theorem form_carrier {d : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (f : Active D w) :
    (formEquiv D hw f).val=tag w f.val.val := rfl

theorem admissible_count {d : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) :
    (avoiding D).card+1=Fintype.card (normalSpace D w) := by
  have eq := Fintype.card_congr (formEquiv D hw)
  rw [Fintype.card_coe] at eq
  rw [←eq]
  have p := Fintype.card_pos (α:=normalSpace D w)
  change Fintype.card {f : normalSpace D w // ¬f=0}+1=_
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

noncomputable def row {d h : ℕ} (D : Finset (Cube d)) (w : Cube d) (a : Fin h → Cube d) :
    normalSpace D w →ₗ[ZMod 2] (Fin h → Cube 1) where
  toFun f := fun i => f.val (a i-w)
  map_add' := by intro _ _;rfl
  map_smul' := by intro _ _;rfl

theorem row_apply {d h : ℕ} (D : Finset (Cube d)) (w : Cube d) (a : Fin h → Cube d) (f : normalSpace D w) (i : Fin h) :
    row D w a f i=f.val (a i-w) := rfl

def signal {h : ℕ} : Fin h → Cube 1 := fun _ _ => 1

theorem row_fibre {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (f : Active D w) (a : Fin h → Cube d) :
    formEquiv D hw f ∈ votes (fun s : ↥(avoiding D) => s.val) a ↔ row D w a f.val=signal := by
  rw [votes_iff]
  have nz : (fun _ : Fin 1 => (1:ZMod 2))≠0 := fun e => (one_ne_zero : (1:ZMod 2)≠0) (congrFun e 0)
  constructor
  · intro g
    apply funext
    intro i
    have mem := g i
    rw [form_carrier] at mem
    exact binary_value (mem_filter.mp mem).2 nz
  · intro e i
    rw [form_carrier]
    exact mem_filter.mpr ⟨mem_univ _,fun z => nz ((congrFun e i).symm.trans z)⟩

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.form_carrier
#print axioms Green51HiddenFlatSampling.admissible_count
#print axioms Green51HiddenFlatSampling.row_apply
#print axioms Green51HiddenFlatSampling.row_fibre
