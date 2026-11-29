import Green53RankScheduleBounds
import Green53NumberedColourTests

/-! # Transferring label types and their doubled intersections to numbered partitions -/

open scoped Pointwise

open Function Green53QuadraticProfiles Green53ColourProducts
open scoped Classical Pointwise
namespace Green53MaskSpectrum

variable {U V I : Type*}

theorem listed_doubles [Add U] (q : U→V) (e : V≃I) (J : Set I) :
    (⋂ i∈J,numbered_cell q e i + numbered_cell q e i)=selected_doubles q (e ⁻¹' J) := by
  ext z
  simp only [Set.mem_iInter]
  constructor
  · intro hit y hy
    simpa [numbered_cell] using hit (e y) hy
  · intro hit i hi
    exact hit (e.symm i) (by simpa using hi)

theorem reindex_bits (d : ℕ) (tag : V→ℕ) (e : V≃I) (J : Set I) :
    type_flags d (tag ∘ e.symm) J=type_flags d tag (e ⁻¹' J) := by
  unfold type_flags
  apply List.map_congr_left
  intro i _
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨e.symm v,by simpa using hv,he⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨e v,hv,by simpa using he⟩

theorem image_bits (d : ℕ) (tag : V→ℕ) (e : V≃I) (Y : Set V) :
    type_flags d (tag ∘ e.symm) (e '' Y)=type_flags d tag Y := by
  rw [reindex_bits,e.injective.preimage_image]

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.listed_doubles
#print axioms Green53MaskSpectrum.reindex_bits
#print axioms Green53MaskSpectrum.image_bits
