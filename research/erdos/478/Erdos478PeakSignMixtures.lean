import Erdos478ScalarPeakMass

/-! The extremal scalar atom of a sign mixture receives contributions
exactly from the rows of minimum Hamming weight. -/
namespace Erdos478.ScalarPeaks
open Equiv Finset FrobeniusCounts ParityResolved LowGapAction JacobiClasses
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] (k : I → ℕ)

def scalarIndicator (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then 1 else 0

def peakMixture (P : (I → ℤˣ) → Prop) (h : ℕ) :=
  uniform {s : I → ℤˣ // P s} (fun s ↦ if oddCoordinates s.val=h then rowMass k s.val else 0)

theorem criterion_peak_mean (two : ∀ i,2≤k i) (P : (I → ℤˣ) → Prop) {h c N : ℕ}
    (least : ∀ s,P s → h≤oddCoordinates s) (total : ∑ i,k i=N) (cut : c+2*h=N) :
    criterionMean k P (fun π ↦ scalarIndicator (fun n ↦ n=c) (∑ i,pointCount (π i)))=peakMixture k P h := by
  unfold criterionMean peakMixture
  apply congrArg (uniform _)
  funext s
  apply Eq.trans ?_ (row_top_mass k two s.val (least s.val s.prop))
  apply congrArg (uniform _)
  funext π
  dsimp only [scalarIndicator]
  by_cases hit : (∑ i,pointCount (π i).val)=c
  · rw [if_pos hit,if_pos (by omega)]
  · rw [if_neg hit,if_neg (by omega)]

#print axioms scalarIndicator
#print axioms peakMixture
#print axioms criterion_peak_mean
end
end Erdos478.ScalarPeaks
