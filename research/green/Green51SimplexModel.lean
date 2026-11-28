import Green51FifteenSection
import Green51SystematicChecks
import Green51PairedTypes

/-! # A representative for the fifteen-point orbit -/

open Finset Green50Downsets Green50Sharp Green51SystematicChecks Green51TenDimensions
open scoped Pointwise
namespace Green51SimplexSection
local notation "V" => Cube 10

def units : List ℕ := [0,1,2,4,8,16,32,64,128,256,512]
def extras : List ℕ := [685,822,967,1016]
def model : Finset V := rows 10 units ∪ rows 10 extras

theorem model_card : model.card=15 := by decide +kernel

theorem model_free (T : Finset V) (sub : T⊆model) (sz : T.card=4 ∨ T.card=6) :
    (∑ t∈T,t)≠0 :=
  no_short_sum 10 units extras (by decide +kernel) (by decide +kernel) T sub sz

theorem model_no_affine : ¬∃ p, FlatAt model p := by
  have no : ¬FlatAt model 0 := by
    intro h
    obtain ⟨T,sub,sz,zero⟩ := (Green51SparseDimensions.linear_three_iff model
      (by rw [model_card];decide)).mp ((flat_zero model).mp h)
    exact model_free T sub sz zero
  rintro ⟨p,h⟩
  obtain ⟨T,sub,sz,_⟩ := Green51PairedTypes.sixteen_relation no h
  have bound := card_le_card sub
  rw [sz,model_card] at bound
  omega

/-- Every extremal fifteen-label set avoiding an affine three-space in ten
binary dimensions can be sent onto the displayed representative. -/
theorem normal_form (A : Finset V) (size : A.card=15) (avoid : ¬FlatAt A 0) :
    ∃ (g : V ≃ₗ[ZMod 2] V) (t : V), A.image (fun x => g x+t)=model := by
  apply affine_unique A model size model_card _ model_free
  intro T sub sz zero
  exact avoid ((flat_zero A).mpr ((Green51SparseDimensions.linear_three_iff A
    (by rw [size];decide)).mpr ⟨T,sub,sz,zero⟩))

end Green51SimplexSection
#print axioms Green51SimplexSection.model_card
#print axioms Green51SimplexSection.model_free
#print axioms Green51SimplexSection.model_no_affine
#print axioms Green51SimplexSection.normal_form
