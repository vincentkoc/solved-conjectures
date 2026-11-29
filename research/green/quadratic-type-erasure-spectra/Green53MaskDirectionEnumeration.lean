import Green53BinaryMaskSections

/-! # Enumerate each lifted direction by its old direction and new column -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts Green53ErasedGeometry
open scoped Classical BigOperators
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

abbrev column_choices (D : Set V) (keep : Bool) := {b : V // keep=true → b∈D}

def section_coordinates (f : U→V) (Y : Set V) (hit : Y.Nonempty) (keep : Bool) :
    (selected_doubles (selector_map f) (with_type Y keep)) ≃
      Σ h : selected_doubles f Y,column_choices (derivative_values f h.val) keep where
  toFun p :=
    let h := (section_test f Y hit keep p.val.1 p.val.2.1 p.val.2.2).mp p.property
    ⟨⟨p.val.2.2,h.2.1⟩,⟨p.val.2.1,h.2.2⟩⟩
  invFun z := ⟨(0,z.2.val,z.1.val),(section_test f Y hit keep 0 z.2.val z.1.val).mpr
    ⟨rfl,z.1.property,z.2.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    change ((0:F),p.val.2.1,p.val.2.2)=p.val
    exact Prod.ext ((section_test f Y hit keep p.val.1 p.val.2.1 p.val.2.2).mp p.property).1.symm rfl
  right_inv z := by rcases z with ⟨⟨h,hh⟩,⟨b,hb⟩⟩;rfl

noncomputable def spectrum_weight [Fintype U] (f : U→V) (Y : Set V) (g : ℕ→ℕ) :=
  ∑ h : selected_doubles f Y,g (Nat.card (derivative_values f h.val))

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.column_choices
#print axioms Green53MaskSpectrum.section_coordinates
#print axioms Green53MaskSpectrum.spectrum_weight
