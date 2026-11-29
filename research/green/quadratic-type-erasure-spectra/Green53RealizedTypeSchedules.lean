import Green53ExactMaskModels

/-! # Every pattern of retained types is realized on the same partition -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53ColourProducts Green53CommonShiftSpace
open scoped Classical
namespace Green53MaskSpectrum

theorem realizes_flags {V : Type*} (d : ℕ) (tag : V→ℕ) (onto : ∀ i,i≤d → ∃ v,tag v=i)
    (bs : List Bool) (length : bs.length=d) :
    ∃ Y : Set V,(∃ v∈Y,tag v=0) ∧ type_flags d tag Y=bs := by
  let Y : Set V := {v | tag v=0 ∨ bs[tag v-1]?.getD false=true}
  obtain ⟨v,hv⟩ := onto 0 (Nat.zero_le _)
  refine ⟨Y,⟨v,Or.inl hv,hv⟩,?_⟩
  have test (i : ℕ) (hi : i<d) : seen tag Y (i+1)=bs[i]'(by omega) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro he
      obtain ⟨x,hx,eq'⟩ : ∃ x∈Y,tag x=i+1 := by simpa [seen] using he
      rcases hx with h|h
      · omega
      · simpa [eq',List.getElem?_eq_getElem,show i<bs.length by omega] using h
    · intro he
      obtain ⟨x,hx⟩ := onto (i+1) hi
      show decide (∃ x∈Y,tag x=i+1)=true
      apply decide_eq_true
      refine ⟨x,Or.inr ?_,hx⟩
      simpa [hx,List.getElem?_eq_getElem,show i<bs.length by omega] using he
  apply List.ext_getElem
  · simp [type_flags,length]
  · intro i hi hi'
    simpa [type_flags] using test i (by omega)

theorem basal_words {d : ℕ} {U V : Type*} [Fintype U] [Fintype V] [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] (E : MaskModel d U V) (bs : List Bool) (length : bs.length=d) :
    ∃ Y : Set V,(∃ v∈Y,E.tag v=0) ∧ type_flags d E.tag Y=bs ∧
      Nat.card (selected_doubles E.value Y)=rank_schedule 2 bs (fun _ => 1) 1 := by
  have onto (i : ℕ) (hi : i≤d) : ∃ v,E.tag v=i := by
    have h := E.fibres i hi
    have pos : 0 < Nat.card {v // E.tag v=i} := by rw [h];split <;> positivity
    obtain ⟨v,hv⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨v,hv⟩
  obtain ⟨Y,hit,he⟩ := realizes_flags d E.tag onto bs length
  exact ⟨Y,hit,he,by rw [←weight_one,E.law Y (by simpa [seen] using hit),he]⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.realizes_flags
#print axioms Green53MaskSpectrum.basal_words
