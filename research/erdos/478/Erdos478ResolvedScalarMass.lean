import Erdos478PeakSignMixtures
import Erdos478PeakMassInjection

/-! With a single admissible sign row the entire scalar peak density
is its extremal mass. A single real number separates all possible rows. -/
namespace Erdos478.ScalarPeaks
open Finset Equiv FrobeniusCounts ParityResolved JacobiClasses
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] (k : I → ℕ)

theorem singleton_peak_mass (P : (I → ℤˣ) → Prop) (s : I → ℤˣ)
    (hp : ∀ t,P t ↔ s=t) :
    peakMixture k P (oddCoordinates s)=rowMass k s := by
  classical
  let z : {t // P t} := ⟨s,(hp s).mpr rfl⟩
  have eq (t : {t // P t}) : t.val=s := ((hp t.val).mp t.prop).symm
  have unique (t : {t // P t}) : t=z := Subtype.ext (eq t)
  have one : (univ : Finset {t // P t})={z} := by ext t;simp [unique t]
  have card : Fintype.card {t // P t}=1 := by rw [←card_univ,one,card_singleton]
  change (∑ t : {x // P x},if oddCoordinates t.val=oddCoordinates s then rowMass k t.val else 0)/(Fintype.card {x // P x}:ℝ)=_
  rw [card,one,sum_singleton]
  simp [z]

#print axioms singleton_peak_mass
end
end Erdos478.ScalarPeaks
