import Green33RecordCoreSize
import Green33StrictHoleCompletion
import Green33SharpRadixFamilies

/-! A record-matching anchored repair through order 195 yields an unweighted
strict seed on the same cyclic group within the same budget. -/
open Finset
open scoped Pointwise
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

theorem same_order_completion (A L : Finset (ZMod M)) (d : ZMod M → ℕ)
    (size : 3≤(A∪unitSites L d).card) :
    ∃ C : Finset (ZMod M), A∪unitSites L d⊆C ∧ strictSums C=univ ∧
      C.card≤A.card+(unitSites L d).card+(coreRows A L d)ᶜ.card := by
  obtain ⟨C,sub,cost,full⟩ := complete_strict_holes _ size
  exact ⟨C,sub,full,cost.trans (merged_core_holes A (unitSites L d))⟩

theorem record_to_strict (A L : Finset (ZMod M)) (nonempty : A.Nonempty) (b d : ZMod M → ℕ)
    (base : ∀ a∈A,1≤b a) (pos : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a)
    (record : 65*(certificateCost A L b d)^2≤162*(M:ℝ)) (order : M.val≤195) :
    ∃ C : Finset (ZMod M), A∪unitSites L d⊆C ∧ strictSums C=univ ∧
      (C.card:ℝ)≤certificateCost A L b d := by
  let K : ℝ := (A.card:ℝ)+(unitSites L d).card
  let e : ℝ := (coreRows A L d)ᶜ.card
  let T := certificateCost A L b d
  have cutoff := near_record_core A L nonempty b d base pos cover record
  have small : (coreRows A L d)ᶜ.card≤2 := by omega
  have small' : e≤2 := by dsimp only [e]; exact_mod_cast small
  obtain ⟨low,gap,_⟩ := frontier_bounds A L b d base pos cover
  change K≤T at low
  change 2*e≤(T-K)^2 at gap
  have cheap : e≤T-K := by
    have square : e^2≤(T-K)^2 := by nlinarith only [gap,mul_nonneg (show 0≤e by dsimp [e]; positivity) (sub_nonneg.mpr small')]
    exact le_of_sq_le_sq square (sub_nonneg.mpr low)
  have three := record_core_three A L nonempty b d base pos cover record
  obtain ⟨C,sub,full,card⟩ := same_order_completion A L d three
  refine ⟨C,sub,full,?_⟩
  have bound : (C.card:ℝ)≤K+e := by dsimp [K,e]; exact_mod_cast card
  change _≤T
  linarith

#print axioms same_order_completion
#print axioms record_to_strict
end Green33WeightedFrontier
