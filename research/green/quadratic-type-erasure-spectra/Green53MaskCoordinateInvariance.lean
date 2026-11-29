import Green53RankWeightTransitions
import Green53ErasureParameterChange

/-! # Invariance of the full derivative histogram under linear coordinate changes -/

open scoped Pointwise

open Green53ErasedGeometry Green53ColourProducts
open scoped Classical BigOperators
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V U' V' : Type*} [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup U'] [Module F U']
  [AddCommGroup V'] [Module F V']

theorem weight_selection_eq (f : U→V) (Y Z : Set V)
    (same : selected_doubles f Y=selected_doubles f Z) (g : ℕ→ℕ) :
    spectrum_weight f Y g=spectrum_weight f Z g := by
  unfold spectrum_weight
  rw [same]

theorem coordinate_weight (f : U → V) (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') (Y : Set V) (g : ℕ→ℕ) :
    spectrum_weight (fun x => j (f (e.symm x))) (j.symm ⁻¹' Y) g = spectrum_weight f Y g := by
  let L := e.symm.toEquiv.subtypeEquiv (fun z => transport_doubles f e j Y z)
  apply Fintype.sum_equiv L _ _
  intro z
  change g (Nat.card (derivative_values (fun x => j (f (e.symm x))) z.val)) =
    g (Nat.card (derivative_values f (e.symm z.val)))
  obtain ⟨a,ha⟩ := e.surjective z.val
  rw [←ha,e.symm_apply_apply,transport_derivative,←Nat.card_congr (Equiv.Set.image _ _ j.injective)]

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.weight_selection_eq
#print axioms Green53MaskSpectrum.coordinate_weight
