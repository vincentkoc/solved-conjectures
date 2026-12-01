import Erdos722TransversalGridNormalForm
import Erdos722FourScalarPermutations
import Erdos722TwoPencilRigidity

/-! Four rows, four columns and one diagonal recognize all scalar
secants of a four-by-four grid in an arbitrary larger ambient field. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils
variable {S L : Type*} [Field S] [Field L] [CharP S 2] [CharP L 2] [Fintype S]
variable (F : Subfield L) [Fintype F]

theorem four_grid_secants (ss : Fintype.card S=4) (g : S → S → L)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2)) (test : gridTests F g) :
    ∃ σ : S ≃+* F,∀ a b : S×S,∀ t : S,
      g (blend a b t).1 (blend a b t).2=g a.1 a.2+(σ t:L)*(g b.1 b.2-g a.1 a.2) := by
  obtain ⟨c,c0,c1⟩ := third_of_card (V:=S) (by omega : 2<Fintype.card S) 0 1
  obtain ⟨_,e,e0,e1,rep⟩ := grid_normal_form F g test inj c c0 c1
  have fs : Fintype.card F=4 := (Fintype.card_congr e).symm.trans ss
  obtain ⟨σ,hσ⟩ := four_scalar_isomorphism fs e e0 e1
  refine ⟨σ,?_⟩
  intro a b t
  let P := point F (g 0 0) (g 1 0-g 0 0) (g 0 1-g 0 0)
  calc
    _=P (e (blend a b t).1,e (blend a b t).2) := rep _ _
    _=P (blend (e a.1,e a.2) (e b.1,e b.2) (σ t)) := by
      congr 1
      simp only [blend,←hσ,map_add,map_mul,map_sub]
    _=P (e a.1,e a.2)+(σ t:L)*(P (e b.1,e b.2)-P (e a.1,e a.2)) := point_blend ..
    _=_ := by simp only [P,←rep]

theorem four_grid_lines (ss : Fintype.card S=4) (g : S → S → L)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2)) (test : gridTests F g) (a b : S×S) :
    range (fun t ↦ g (blend a b t).1 (blend a b t).2)=line F (g a.1 a.2) (g b.1 b.2) := by
  obtain ⟨σ,secant⟩ := four_grid_secants F ss g inj test
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨σ t,secant a b t⟩
  · rintro ⟨k,rfl⟩
    exact ⟨σ.symm k,by simpa only [σ.apply_symm_apply] using secant a b (σ.symm k)⟩

#print axioms four_grid_secants
#print axioms four_grid_lines
end Erdos722.TransversalGrids
