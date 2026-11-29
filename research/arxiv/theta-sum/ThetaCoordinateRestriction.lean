import ThetaSmallNumeratorMass
import ThetaRemainingNegativeRows

/-! Signed geometric contributions with independently prescribed denominator and numerator sets. -/
namespace Arxiv.«2501.03234».ThetaCoordinateRestriction
open Finset Real ThetaCotangentTriangle ThetaContractedThetaRows ThetaAspectColumns
open ThetaSmallNumeratorMass (term)
noncomputable section

def cell (p j k : ℕ) := 2/(p:ℝ)*weight p (2*j+1)*
    (weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ))
def row (p Y : ℕ) (C : Finset ℕ) (j : ℕ) :=
  ∑ k∈range (start j Y),if k∈C then cell p j k else 0
def mass (p Y : ℕ) (R C : Finset ℕ) := ∑ j∈R,row p Y C j

theorem columns {Y : ℕ} (hY : 0<Y) (p : ℕ) {C : Finset ℕ} (hC : C⊆range (p/2)) :
    mass p Y (range (p/2)) C = 2*∑ k∈C,term p Y k := by
  have ht := transpose hY (p/2) 0 (fun j k => if k∈C then cell p j k else 0)
  simp only [Nat.Ico_zero_eq_range,Nat.zero_max] at ht
  unfold mass row start
  rw [ht]
  have one (k : ℕ) : (∑ j∈Ico (first Y k) (p/2),if k∈C then cell p j k else 0)=
      (if k∈C then 2*term p Y k else 0) := by
    by_cases hk : k∈C
    · simp only [if_pos hk]
      unfold term cell
      simp_rw [mul_sum,sum_div]
      rw [mul_sum]
      apply sum_congr rfl;intro j _;ring
    · simp [hk]
  simp_rw [one]
  rw [←sum_filter,mul_sum]
  have he : (range (p/2)).filter (fun k => k∈C)=C := by
    ext k;simp only [mem_filter];exact ⟨And.right,fun h => ⟨hC h,h⟩⟩
  rw [he]

theorem full {Y : ℕ} (hY : 0<Y) (p : ℕ) :
    mass p Y (range (p/2)) (range (p/2))=retained p Y := by
  rw [columns hY p (by rfl),ThetaSmallNumeratorMass.decompose hY p (p/2)]
  simp [ThetaSmallNumeratorMass.low,ThetaSmallNumeratorMass.high]

theorem remove_columns {Y p : ℕ} (hY : 0<Y) (Q : Finset ℕ) :
    retained p Y-mass p Y (range (p/2)) (ThetaRemainingNegativeRows.outside p Q) =
      2*∑ k∈ThetaRemainingNegativeRows.inside p Q,term p Y k := by
  have h := ThetaSmallNumeratorMass.decompose hY p (p/2)
  simp only [ThetaSmallNumeratorMass.low,ThetaSmallNumeratorMass.high,min_self,Ico_self,
    sum_empty,mul_zero,add_zero] at h
  rw [h,columns hY p (C:=ThetaRemainingNegativeRows.outside p Q) (filter_subset ..)]
  dsimp only [ThetaRemainingNegativeRows.outside,ThetaRemainingNegativeRows.inside]
  rw [←sum_filter_add_sum_filter_not (range (p/2)) (fun k => (2*k+1).primeFactors⊆Q) (fun k => term p Y k)]
  ring

theorem remove_rows (p Y : ℕ) (C P : Finset ℕ) :
    mass p Y (range (p/2)) C-mass p Y (ThetaRemainingNegativeRows.outside p P) C=
      mass p Y (ThetaRemainingNegativeRows.inside p P) C := by
  unfold mass ThetaRemainingNegativeRows.outside ThetaRemainingNegativeRows.inside
  rw [←sum_filter_add_sum_filter_not (range (p/2)) (fun j => (2*j+1).primeFactors⊆P) (row p Y C)]
  ring

#print axioms columns
#print axioms full
#print axioms remove_columns
#print axioms remove_rows
end
end Arxiv.«2501.03234».ThetaCoordinateRestriction
