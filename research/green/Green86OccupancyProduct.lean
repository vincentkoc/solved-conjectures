import Mathlib

/-! Decompose the exponential occupancy weight according to its first
selected frequency. Later frequencies remain in their original order. -/

namespace Green86OccupancyProduct

open Finset

variable {ι X : Type*} [LinearOrder ι]

def later (I : Finset ι) (i : ι) : Finset ι := I.filter (i < ·)

theorem later_later {I : Finset ι} {i j : ι} (h : i<j) :
    later (later I i) j = later I j := by
  ext k; simp only [later,mem_filter]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,h.trans t.2⟩,t.2⟩⟩

theorem smaller {I : Finset ι} {i : ι} (hi : i ∈ I) : (later I i).card < I.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq => by
    have v : i ∈ later I i := by rw [eq]; exact hi
    exact (lt_irrefl i) (mem_filter.mp v).2⟩

theorem expand (I : Finset ι) (f : ι → ℝ) :
    (∏ j ∈ I, (1+f j)) = 1+∑ i ∈ I, f i*∏ j ∈ later I i, (1+f j) := by
  induction I using induction_on_min with
  | empty => simp
  | insert a I small ih =>
    have out : a ∉ I := fun h => (lt_irrefl a) (small a h)
    have allLater : later (insert a I) a=I := by
      ext j
      simp only [later,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|h,lt⟩
        · exact False.elim (lt_irrefl _ lt)
        · exact h
      · intro h
        exact ⟨Or.inr h,small j h⟩
    have same (i : ι) (hi : i∈I) : later (insert a I) i=later I i := by
      ext j
      simp only [later,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|h,lt⟩
        · exact False.elim (not_lt_of_ge (small i hi).le lt)
        · exact ⟨h,lt⟩
      · exact fun h => ⟨Or.inr h.1,h.2⟩
    rw [prod_insert out,sum_insert out,allLater]
    have sums := sum_congr (s₁ := I) (s₂ := I) rfl
      (fun i hi => congrArg (fun T : Finset ι => f i*∏ j ∈ T, (1+f j)) (same i hi))
    rw [sums]
    linear_combination ih

end Green86OccupancyProduct

#print axioms Green86OccupancyProduct.later
#print axioms Green86OccupancyProduct.later_later
#print axioms Green86OccupancyProduct.smaller
#print axioms Green86OccupancyProduct.expand
