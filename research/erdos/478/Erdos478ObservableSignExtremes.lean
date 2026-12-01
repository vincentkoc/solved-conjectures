import Erdos478ParityProductFormula

/-! The two endpoint counts detecting the even and odd sign at the top
of each coordinate. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCounts
open scoped Classical
noncomputable section

def extremeCount (k : ℕ) (t : ℤˣ) := if t=1 then k else k-2

def extremeWeight (k : ℕ) (t : ℤˣ) : ℝ :=
  (if t=1 then 2 else 2*(k.choose 2:ℝ))/k.factorial

theorem extreme_atom (k : ℕ) (hk : 2≤k) (s t : ℤˣ) :
    parityAtom k (extremeCount k t) s=if s=t then extremeWeight k t else 0 := by
  have d₀ : numDerangements 0=1 := by decide
  have d₂ : numDerangements 2=1 := by decide
  have sub : k-(k-2)=2 := by omega
  have bin := Nat.choose_symm hk
  rcases Int.units_eq_one_or t with rfl|rfl <;> rcases Int.units_eq_one_or s with rfl|rfl <;>
    norm_num [extremeCount,parityAtom,signExcess,extremeWeight,sub,bin,d₀,d₂]
  all_goals ring

theorem extreme_weight_pos (k : ℕ) (hk : 2≤k) (t : ℤˣ) : 0<extremeWeight k t := by
  have pos := Nat.choose_pos hk
  unfold extremeWeight
  split <;> positivity

variable {I : Type*} [Fintype I] (k : I → ℕ)
theorem extreme_mass (two : ∀ i,2≤k i) (W : Subgroup (I → ℤˣ)) (z t : I → ℤˣ) :
    parityMean W z (fun π : (i : I) → Perm (Fin (k i)) ↦
      if ∀ i, LowGapAction.pointCount (π i)=extremeCount (k i) (t i) then 1 else 0)=
      if t*z⁻¹∈W then (∏ i,extremeWeight (k i) (t i))/(Fintype.card W:ℝ) else 0 := by
  have fit (i : I) : extremeCount (k i) (t i)≤k i := by unfold extremeCount; split <;> omega
  rw [rectangle_by_sign two _ fit]
  have card : Fintype.card (signCoset W z)=Fintype.card W := Fintype.card_congr (cosetLabelEquiv W z).symm
  have pick (s : signCoset W z) :
      (∏ i,parityAtom (k i) (extremeCount (k i) (t i)) (s.val i))=
        if s.val=t then ∏ i,extremeWeight (k i) (t i) else 0 := by
    simp_rw [extreme_atom _ (two _) ]
    by_cases h : s.val=t
    · simp [h]
    · obtain ⟨i,hi⟩ : ∃ i,s.val i≠t i := by simpa [funext_iff] using h
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  change (∑ s : signCoset W z, _)/(Fintype.card (signCoset W z):ℝ)=_
  simp_rw [pick]
  rw [card]
  by_cases h : t*z⁻¹∈W
  · let u : signCoset W z := ⟨t,h⟩
    have el (s : signCoset W z) : (s.val=t) ↔ s=u := ⟨fun he ↦ Subtype.ext he,fun he ↦ congrArg Subtype.val he⟩
    simp [el,h]
  · have ne (s : signCoset W z) : s.val≠t := fun eq ↦ h (eq ▸ s.prop)
    simp [ne,h]

#print axioms extremeCount
#print axioms extremeWeight
#print axioms extreme_atom
#print axioms extreme_weight_pos
#print axioms extreme_mass
end
end Erdos478.ParityResolved
