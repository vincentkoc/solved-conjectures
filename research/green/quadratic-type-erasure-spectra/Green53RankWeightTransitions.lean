import Green53DoubledDerivativeCosets
import Green53WeightedMaskCounts

/-! # Exact rank-weight transition for each retained or erased label type -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts Green53ErasedGeometry
open scoped Classical BigOperators
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [Fintype U] [Fintype V] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

theorem section_weight (E : BalancedModel U V) (Y : Set V) (hit : Y.Nonempty) (keep : Bool) (g : ℕ→ℕ) :
    spectrum_weight (selector_map E.value) (with_type Y keep) g =
      spectrum_weight E.value Y (rank_step (Nat.card V) keep g) := by
  classical
  let e := section_coordinates E.value Y hit keep
  let K (z : selected_doubles (selector_map E.value) (with_type Y keep)) :=
    g (Nat.card (derivative_values (selector_map E.value) z.val))
  change (∑ z,K z)=_
  rw [←e.symm.sum_comp K,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [←column_weight (derivative_values E.value h.val) keep g]
  apply Finset.sum_congr rfl
  intro b _
  change g (Nat.card (derivative_values (selector_map E.value) ((0:F),b.val,h.val)))=_
  rw [selector_derivative_count E (zero_in_derivatives E.value hit h.property)]
  split_ifs <;> rfl

theorem weight_congr (f : U→V) (Y : Set V) (g g' : ℕ→ℕ)
    (eq' : ∀ h : selected_doubles f Y,g (Nat.card (derivative_values f h.val))=g' (Nat.card (derivative_values f h.val))) :
    spectrum_weight f Y g = spectrum_weight f Y g' :=
  Finset.sum_congr rfl (fun x _ => eq' x)

theorem weight_mono (f : U→V) (Y : Set V) (g g' : ℕ→ℕ) (le : ∀ m,g m≤g' m) :
    spectrum_weight f Y g ≤ spectrum_weight f Y g' :=
  Finset.sum_le_sum (fun x _ => le _)

theorem weight_positive (E : BalancedModel U V) (Y : Set V) (g : ℕ→ℕ) (pos : 0<g 1) :
    0<spectrum_weight E.value Y g := by
  let z : selected_doubles E.value Y := ⟨0,zero_difference _ (uniform_surjective _ E.balanced) _⟩
  have zero : derivative_values E.value (0:U)={0} := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      simp [ZModModule.add_self]
    · rintro rfl
      exact ⟨0,by simp [ZModModule.add_self]⟩
  have kernel : Nat.card (derivative_values E.value z.val)=1 := by
    change Nat.card (derivative_values E.value (0:U))=1
    rw [zero];simp
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,Finset.mem_univ _,kernel ▸ pos⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.section_weight
#print axioms Green53MaskSpectrum.weight_congr
#print axioms Green53MaskSpectrum.weight_mono
#print axioms Green53MaskSpectrum.weight_positive
