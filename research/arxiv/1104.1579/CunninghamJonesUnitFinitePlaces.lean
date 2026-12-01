import CunninghamJonesPrimeSupportUnits
import Mathlib.RingTheory.DedekindDomain.SInteger

/-! The factor values are ordinary number-field S-units at the places above 2 and 3. -/
namespace CunninghamChain.JonesUnitEquations
open NumberField IsDedekindDomain
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

def finitePlaces : Set (HeightOneSpectrum (𝓞 K)) := {v | (6 : 𝓞 K) ∈ v.asIdeal}

theorem localRing_le_integer : localRing K ≤ ((finitePlaces K).integer K).restrictScalars ℤ := by
  apply Algebra.adjoin_le
  rintro x (hx|h)
  · intro v _
    exact v.valuation_le_one (⟨x,hx⟩ : 𝓞 K)
  · obtain rfl : x=(6:K)⁻¹ := h
    intro v hv
    have one := (v.valuation_eq_one_iff_notMem (K:=K) (r:=(6:𝓞 K))).mpr hv
    rw [map_ofNat] at one
    rw [map_inv₀,one,inv_one]

theorem ordinary_unit {u : K} (h : SupportedUnit u) :
    Units.mk0 u h.1 ∈ (finitePlaces K).unit K := by
  intro v hv
  change v.valuation K u=1
  have a := localRing_le_integer K h.2.1
  have b := localRing_le_integer K h.2.2
  exact eq_one_of_one_le_mul_left (a v hv) (b v hv) (by rw [←map_mul,mul_inv_cancel₀ h.1,map_one])

#print axioms ordinary_unit
end
end CunninghamChain.JonesUnitEquations
