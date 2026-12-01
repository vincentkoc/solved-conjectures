import Erdos478ObservableSignExtremes
import Erdos478DisjointGapCountSupport

/-! The sharp upper limit on the sum of the counts for each sign coset. -/
namespace Erdos478.ParityResolved
open Equiv Finset DiscriminantCharacters FrobeniusCounts LowGapAction
open scoped Classical
noncomputable section

theorem count_le_extreme {k : ℕ} (π : Perm (Fin k)) : pointCount π≤extremeCount k (Perm.sign π) := by
  have tot := fixed_moved_total π
  unfold extremeCount
  split
  · omega
  · rename_i h
    have hn : π≠1 := fun he ↦ h (he ▸ map_one Perm.sign)
    have low := Perm.two_le_card_support_of_ne_one hn
    omega

def oddCoordinates {I : Type*} [Fintype I] (t : I → ℤˣ) : ℕ :=
  (univ.filter fun i ↦ t i≠1).card

theorem extreme_sum {I : Type*} [Fintype I] (k : I → ℕ) (two : ∀ i,2≤k i) (t : I → ℤˣ) :
    (∑ i,extremeCount (k i) (t i))+2*oddCoordinates t=∑ i,k i := by
  have part (i : I) : extremeCount (k i) (t i)+(if t i≠1 then 2 else 0)=k i := by
    by_cases h : t i=1 <;> simp [extremeCount,h,Nat.sub_add_cancel (two i)]
  have sum := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ part i)
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_comm] at sum
  exact sum

def minOdd {I : Type*} [Fintype I] (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) : ℕ :=
  Nat.find (show ∃ n,∃ s : signCoset W z,oddCoordinates s.val=n from
    ⟨_,⟨z,by simp⟩,rfl⟩)

theorem minOdd_spec {I : Type*} [Fintype I] (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) :
    (∃ s : signCoset W z,oddCoordinates s.val=minOdd W z) ∧
    ∀ s : signCoset W z,minOdd W z≤oddCoordinates s.val := by
  unfold minOdd
  let P (n : ℕ) := ∃ s : signCoset W z,oddCoordinates s.val=n
  have existsP : ∃ n,P n := ⟨_,⟨z,by simp⟩,rfl⟩
  exact ⟨Nat.find_spec (p:=P) existsP,fun s ↦ Nat.find_min' (p:=P) existsP ⟨s,rfl⟩⟩

theorem parity_ceiling {I : Type*} [Fintype I] (k : I → ℕ) (two : ∀ i,2≤k i)
    (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) :
    parityMean W z (fun π : (i : I) → Perm (Fin (k i)) ↦
      if (∑ i,k i)<(∑ i,pointCount (π i))+2*minOdd W z then 1 else 0)=0 := by
  have bound (t : signCoset W z) (π : signRows (fun i ↦ Fin (k i)) t.val) :
      (∑ i,pointCount (π i).val)+2*minOdd W z≤∑ i,k i := by
    have le : (∑ i,pointCount (π i).val)≤∑ i,extremeCount (k i) (t.val i) :=
      sum_le_sum fun i _ ↦ (count_le_extreme (π i).val).trans_eq (congrArg (extremeCount (k i)) (π i).prop)
    rw [←extreme_sum k two t.val]
    exact Nat.add_le_add le (Nat.mul_le_mul_left _ ((minOdd_spec W z).2 t))
  unfold parityMean
  have zero (t : signCoset W z) (π : signRows (fun i ↦ Fin (k i)) t.val) :
      (if (∑ i,k i)<(∑ i,pointCount (π i).val)+2*minOdd W z then (1:ℝ) else 0)=0 :=
    if_neg (not_lt.mpr (bound t π))
  simp only [zero]
  simp [uniform]

#print axioms count_le_extreme
#print axioms oddCoordinates
#print axioms extreme_sum
#print axioms minOdd
#print axioms minOdd_spec
#print axioms parity_ceiling
end
end Erdos478.ParityResolved
