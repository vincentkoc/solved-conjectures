import Erdos478LargeGapSymmetricActions
import Erdos478SepticSwapCertificate

/-! Exact ordinary prime law for the count at a certified prime gap. -/

namespace Erdos478.FrobeniusCertificates
open Polynomial Finset Equiv Filter Topology FrobeniusCounts BinaryGap FirstCollision GapSieve
  GapDensity SplittingDensity LowGapAction
open scoped Classical
noncomputable section

theorem marginal_law (pit : DegreeOnePrimeIdealTheorem) {k : ℕ} (prime : k.Prime)
    (cert : certifiedLength k) (E : ℕ → Prop) :
    Tendsto (fun X ↦ fraction X (fun p ↦ E (endpoints k p).card)) atTop
      (𝓝 (uniform (Perm (Fin k)) (fun g ↦ if E (pointCount g) then 1 else 0))) := by
  let s : Finset ℕ := {k}
  let K := FieldOf s
  let : NumberField K := ⟨⟩
  let : Normal ℚ K := SplittingField.instNormal _
  let : IsGalois ℚ K := { to_isSeparable := inferInstance,to_normal := inferInstance }
  have mem : k∈s := mem_singleton_self _
  have pos (j : ℕ) (hj : j∈s) : 0<j := (mem_singleton.mp hj) ▸ prime.pos
  have sp := gap_splits pos mem
  let e := rootLabels K prime.pos sp
  have onto := RelativeGap.full_relative K ∅ prime (by simp) (by simpa using sp) e (by
    obtain ⟨g,h⟩ := certified_swap K prime sp cert
    exact ⟨g,by simp,h⟩)
  have sur : Function.Surjective (numberedAction K e) := by
    intro u
    obtain ⟨g,h⟩ := onto u
    exact ⟨g.val,h⟩
  let P (a : s → ℕ) := E (a ⟨k,mem⟩)
  have eq : density s P=uniform (Perm (Fin k)) (fun g ↦ if E (pointCount g) then 1 else 0) := by
    rw [←quotient_mean _ sur]
    unfold density
    congr 1
    funext g
    change (if E (fixedGap K k g) then (1:ℝ) else 0)=_
    rw [←numbered_fixed K e]
  rw [←eq]
  exact density_limit pit s (fun j hj ↦ (mem_singleton.mp hj) ▸ prime.two_le) P _ 0 (fun _ _ _ ↦ Iff.rfl)

theorem zero_law (pit : DegreeOnePrimeIdealTheorem) {k : ℕ} (prime : k.Prime) (cert : certifiedLength k) :
    Tendsto (fun X ↦ fraction X (fun p ↦ (endpoints k p).card=0)) atTop
      (𝓝 ((numDerangements k:ℝ)/k.factorial)) := by
  rw [←PoissonGaps.Septic.symmetric_zero]
  convert! marginal_law pit prime cert (·=0) using 2
  congr!

#print axioms marginal_law
#print axioms zero_law
end
end Erdos478.FrobeniusCertificates
