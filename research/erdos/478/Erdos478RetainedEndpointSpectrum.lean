import Erdos478DisjointGapCountSupport
import Erdos478AdaptiveExactGapCounts
import Erdos478ExactScheduleIndependence

/-! The exact positive-density spectrum of distinct upper factorial endpoints. -/

namespace Erdos478.DiscriminantCharacters
open Finset Equiv Filter Topology LowGapAction FrobeniusCounts GapSieve GapDensity GapBands SplittingDensity
open scoped Classical
noncomputable section

theorem all_prime_lengths (k : ℕ) :
    (∃ i : Fin 14,lengthAt i=k) ↔ k.Prime ∧ 23≤k ∧ k≤79 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact length_conditions i
  · rintro ⟨prime,lo,hi⟩
    have cover : ∀ a : Fin 80,a.val.Prime → 23≤a.val → ∃ i : Fin 14,lengthAt i=a.val := by
      decide +kernel
    exact cover ⟨k,by omega⟩ prime lo

theorem mem_all_upper (p j : ℕ) :
    j∈upperIndices univ p ↔ ∃ k : ℕ,k.Prime ∧ 23≤k ∧ k≤79 ∧ k+1≤j ∧ j<p ∧
      (j-k).factorial%p=j.factorial%p := by
  simp only [upperIndices,joined,mem_biUnion,mem_image,mem_univ,true_and,endpoints,mem_filter,mem_Ico]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,⟨lo,hi⟩,same⟩
    obtain ⟨pr,lb,ub⟩ := length_conditions i
    exact ⟨_,pr,lb,ub,lo,hi,same⟩
  · rintro ⟨k,pr,lb,ub,lo,hi,same⟩
    obtain ⟨i,rfl⟩ := (all_prime_lengths k).mpr ⟨pr,lb,ub⟩
    exact ⟨primeAt i,⟨i,rfl⟩,⟨lo,hi⟩,same⟩

theorem retained_spectrum (pit : DegreeOnePrimeIdealTheorem) (s : Finset (Fin 14)) (b : ℕ) :
    ∃ d : ℝ,Tendsto (fun X ↦ fraction X (fun p ↦ (upperIndices s p).card=b)) atTop (𝓝 d) ∧
      (0<d ↔ b≤∑ i∈s,lengthAt i ∧ (∑ i∈s,lengthAt i)-b≠1) :=
  ⟨_,retained_law pit (fun v ↦ v s=b),retained_mass_pos s b⟩

theorem total_degrees : ∑ i,lengthAt i=714 := by decide +kernel

theorem full_range_iff (b : ℕ) :
    (b≤∑ i,lengthAt i ∧ (∑ i,lengthAt i)-b≠1) ↔ b≤712 ∨ b=714 := by
  rw [total_degrees]
  omega

theorem full_mass :
    jointMean (fun b ↦ (∑ i,b i)=714) = ∏ i,(1:ℝ)/(lengthAt i).factorial := by
  calc
    _ = jointMean (fun b ↦ ∀ i,b i=lengthAt i) := by
      unfold jointMean
      congr 1
      funext π
      have le (i : Fin 14) (_ : i∈(univ : Finset (Fin 14))) : pointCount (π i)≤lengthAt i := by
        have := fixed_moved_total (π i)
        omega
      have eq : ((∑ i,pointCount (π i))=714) ↔ ∀ i,pointCount (π i)=lengthAt i := by
        rw [←total_degrees,sum_eq_sum_iff_of_le le]
        simp
      by_cases h : ∀ i,pointCount (π i)=lengthAt i
      · rw [if_pos (eq.mpr h),if_pos h]
      · rw [if_neg (fun v ↦ h (eq.mp v)),if_neg h]
    _ = _ := (rectangle_mean (fun i z ↦ z=lengthAt i)).trans (by
      apply prod_congr rfl
      intro i _
      have h := permutation_atom (lengthAt i) (lengthAt i) le_rfl
      simp only [Nat.choose_self,Nat.sub_self,numDerangements_zero,mul_one,Nat.cast_one] at h
      convert! h using 2
      congr!)

theorem full_density (pit : DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X ↦ fraction X (fun p ↦ (upperIndices univ p).card=714)) atTop
      (𝓝 (∏ i,(1:ℝ)/(lengthAt i).factorial)) := by
  rw [←full_mass]
  exact retained_law pit (fun v ↦ v univ=714)

#print axioms all_prime_lengths
#print axioms mem_all_upper
#print axioms retained_spectrum
#print axioms total_degrees
#print axioms full_range_iff
#print axioms full_mass
#print axioms full_density
end
end Erdos478.DiscriminantCharacters
