import Green53BinaryMaskSections

/-! # The doubled fibre of a new nonzero type is independent of its label -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def old_section (Y : Set (F × V)) : Set V := {v | (0,v)∈Y}
noncomputable def new_section (Y : Set (F × V)) : Bool := decide (∃ v,(1,v)∈Y)

theorem full_type_selection (f : U→V) (Y : Set (F × V)) :
    selected_doubles (selector_map f) Y =
    selected_doubles (selector_map f) (with_type (old_section Y) (new_section Y)) := by
  ext z
  rcases z with ⟨a,b,h⟩
  constructor
  · intro all y hy
    obtain ⟨c,v⟩ := y
    rcases hy with ⟨hc,hv⟩|⟨hc,hk⟩
    · change c=0 at hc
      subst c
      exact all _ hv
    · change c=1 at hc
      subst c
      obtain ⟨w,hw⟩ : ∃ w,(1,w)∈Y := by simpa [new_section] using hk
      exact (selector_one_double f v b a h).mpr ((selector_one_double f w b a h).mp (all _ hw))
  · intro all ⟨c,v⟩ hv
    apply all
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) c with rfl|rfl
    · exact Or.inl ⟨rfl,hv⟩
    · exact Or.inr ⟨rfl,by simpa [new_section] using (show ∃ w,(1,w)∈Y from ⟨v,hv⟩)⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.old_section
#print axioms Green53MaskSpectrum.new_section
#print axioms Green53MaskSpectrum.full_type_selection
