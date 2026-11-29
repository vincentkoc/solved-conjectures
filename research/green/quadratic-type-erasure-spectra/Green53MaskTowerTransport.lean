import Green53TriangularMaskLaws

/-! # Coordinate changes preserve the individual label types and their rank laws -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V U' V' : Type*} [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup U'] [Module F U']
  [AddCommGroup V'] [Module F V']

theorem reindexed_seen (tag : V→ℕ) (j : V ≃ₗ[F] V') (Y : Set V') (i : ℕ) :
    seen (tag ∘ j.symm) Y i=seen tag (j ⁻¹' Y) i := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨j.symm y,by simpa using hy,he⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨j y,hy,by simpa using he⟩

noncomputable def reindex_mask {d : ℕ} (E : MaskModel d U V) (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') :
    MaskModel d U' V' where
  toBalancedModel := transport_balanced E.toBalancedModel e j
  tag := E.tag ∘ j.symm
  bounded v := E.bounded _
  order := (Nat.card_congr j.symm.toEquiv).trans E.order
  fibres i hi := (Nat.card_congr (j.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl))).trans (E.fibres i hi)
  law Y seen0 g := by
    have pre : j.symm ⁻¹' (j ⁻¹' Y)=Y := by ext;simp
    have old := E.law (j ⁻¹' Y) ((reindexed_seen E.tag j Y 0) ▸ seen0) g
    change spectrum_weight (fun x => j (E.value (e.symm x))) Y g=_
    calc spectrum_weight (fun x => j (E.value (e.symm x))) Y g =
            spectrum_weight E.value (j ⁻¹' Y) g := by simpa only [pre] using coordinate_weight E.value e j (j ⁻¹' Y) g
         _ = _ := by simpa only [type_flags,reindexed_seen] using old

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.reindexed_seen
#print axioms Green53MaskSpectrum.reindex_mask
