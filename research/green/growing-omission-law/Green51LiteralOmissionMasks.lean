import Green51RestrictedOmissionMarks
import Green51SliceRepresentationMasks

/-! # Missing directions of the literal binary self-sumset -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green53BasisHoles Green51PopularLayers
open scoped Classical Pointwise

noncomputable def omitted {n : ℕ} (A : Finset (Cube n)) := (A+A)ᶜ

theorem omission_antitone (n : ℕ) : Antitone (@omitted n) := by
  intro A B h
  exact compl_subset_compl.mpr (add_subset_add h h)

theorem omission_bit {n : ℕ} (A : Finset (Cube n)) (v : Cube n) :
    mark omitted v A=(0:ℝ)^(representatives A v).card := by
  have cancel (x : Cube n) : x+x=0 := by
    ext j
    change x j+x j=0
    rw [←two_mul]
    rw [show (2:ZMod 2)=0 by decide,zero_mul]
  have iff : v∈A+A ↔ (representatives A v).Nonempty := by
    rw [Finset.mem_add]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
      rwa [show x+y+x=y by rw [add_right_comm,cancel,zero_add]]
    · rintro ⟨x,h⟩
      obtain ⟨hx,hy⟩ := mem_filter.mp h
      exact ⟨x,hx,v+x,hy,by rw [add_left_comm,cancel,add_zero]⟩
  by_cases h : v∈A+A
  · simp [mark,omitted,h,zero_pow (card_pos.mpr (iff.mp h)).ne']
  · have e := not_nonempty_iff_eq_empty.mp (fun hr => h (iff.mpr hr))
    simp [mark,omitted,h,e]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.omission_antitone
#print axioms Green51GrowingOmissionLaw.omission_bit
