import Green53TriangularMaskLaws
import Green53MinimalQuadraticTestModels

/-! # The innermost pair of labels starts the rank distribution at one -/

open scoped Pointwise

open Green53QuadraticProfiles Green53CommonShiftSpace Green53ColourProducts Green53ErasedGeometry
open scoped Classical
namespace Green53MaskSpectrum

noncomputable def initial_mask : MaskModel 0 (Binary 1) (Binary 1) where
  toBalancedModel := one_class.toBalancedModel
  tag _ := 0
  bounded _ := le_rfl
  order := by simp [Binary,Nat.card_eq_fintype_card]
  fibres i hi := by
    obtain rfl : i=0 := by omega
    simp [Binary,Nat.card_eq_fintype_card]
  law Y seen0 g := by
    obtain ⟨v,hv,_⟩ : ∃ v∈Y,(0:ℕ)=0 := by simpa [seen] using seen0
    have sub : selected_doubles (id : Binary 1→Binary 1) Y = {0} := by
      ext h
      constructor
      · intro hit
        obtain ⟨x,he,hz⟩ := (cell_double_iff _ _ _).mp (hit v hv)
        exact add_left_cancel (a:=x) (b:=h) (c:=0) (by simpa [show x=v from he] using hz)
      · rintro rfl
        exact zero_difference _ Function.surjective_id Y
    change spectrum_weight (id : Binary 1→Binary 1) Y g=g 1
    unfold spectrum_weight
    let z : selected_doubles (id : Binary 1→Binary 1) Y := ⟨0,zero_difference _ Function.surjective_id Y⟩
    have dz : derivative_values id z.val=({0} : Set (Binary 1)) := by
      ext w
      constructor
      · rintro ⟨v,rfl⟩
        simp [z,ZModModule.add_self]
      · rintro rfl
        exact ⟨0,by simp [z]⟩
    rw [Finset.sum_eq_single z,dz]
    · simp
    · intro b _ ne
      apply (ne _).elim
      apply Subtype.ext
      exact (Set.ext_iff.mp sub b.val).mp b.property
    · intro missing
      exact (missing (Finset.mem_univ _)).elim

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.initial_mask
