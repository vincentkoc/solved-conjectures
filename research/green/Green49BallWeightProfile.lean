import Green49BallCoordinateSections

/-! # Binomial coordinates for the partial-cover profile -/

open Finset
open scoped Classical

namespace Green49BallWeightProfile

open Green49CosetInformationSets Green49BallCoordinateSections

/-- The number of outside words available when the inside weight is `i`. -/
def sectionSize (b r i : ℕ) : ℕ :=
  if i ≤ r then ∑ j ∈ range (r-i+1), b.choose j else 0

/-- The number of points the lightest `m` cosets of a coordinate `d`-space cover. -/
def profile (d b r m : ℕ) : ℕ :=
  ∑ i ∈ range (d+1), d.choose i * min m (sectionSize b r i)

variable {I : Type*} [Fintype I]

theorem weight_card (x : I → F) : weight x = (univ.filter (fun i => x i ≠ 0)).card := by
  classical
  rw [card_eq_sum_ones, sum_filter]
  unfold weight
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [h]

/-- Counting supports gives the exact multiplicity of each possible weight. -/
theorem layer_card (i : ℕ) :
    (univ.filter (fun x : I → F => weight x = i)).card = (Fintype.card I).choose i := by
  classical
  let S (x : I → F) := univ.filter (fun j => x j ≠ 0)
  let word (t : Finset I) : I → F := fun j => if j ∈ t then 1 else 0
  have read_word (t : Finset I) : S (word t) = t := by ext; simp [S,word]
  have word_read (x : I → F) : word (S x) = x := by
    funext j
    rcases (show ∀ a : F, a = 0 ∨ a = 1 from by decide) (x j) with h|h <;> simp [S,word,h]
  rw [← card_univ (α := I), ← card_powersetCard]
  apply card_bij' (fun x _ => S x) (fun t _ => word t)
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (weight_card x).symm.trans (mem_filter.mp hx).2⟩
  · intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [weight_card]
    exact congrArg card (read_word t) |>.trans (mem_powersetCard.mp ht).2
  · exact fun x _ => word_read x
  · exact fun t _ => read_word t

theorem section_card (i r : ℕ) :
    (univ.filter (fun y : I → F => i + weight y ≤ r)).card = sectionSize (Fintype.card I) r i := by
  classical
  by_cases h : i ≤ r
  · rw [sectionSize, if_pos h]
    simp_rw [← layer_card (I := I)]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_range]
    omega
  · have none (y : I → F) : ¬ i + weight y ≤ r := by omega
    simp [sectionSize, h, none]

/-- Grouping the pivot words by weight gives the explicit finite profile. -/
theorem sum_profile (b r m : ℕ) :
    (∑ u : I → F, min m (sectionSize b r (weight u))) = profile (Fintype.card I) b r m := by
  classical
  let f (i : ℕ) := min m (sectionSize b r i)
  have le (x : I → F) : weight x ≤ Fintype.card I := by
    rw [weight_card]
    exact card_le_univ _
  have cover (x : I → F) (_ : x ∈ univ) : weight x ∈ range (Fintype.card I + 1) :=
    mem_range.mpr (by have := le x; omega)
  unfold profile
  simp_rw [← layer_card (I := I)]
  change (∑ u : I → F, f (weight u)) = ∑ i ∈ range (Fintype.card I+1),
    (univ.filter (fun u : I → F => weight u = i)).card * f i
  calc
    _ = ∑ i ∈ range (Fintype.card I + 1),
        ∑ u ∈ univ.filter (fun u : I → F => weight u = i), f (weight u) :=
      (sum_fiberwise_of_maps_to cover _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      exact sum_const_nat (fun u hu => congrArg f (mem_filter.mp hu).2)

end Green49BallWeightProfile

#print axioms Green49BallWeightProfile.layer_card
#print axioms Green49BallWeightProfile.section_card
#print axioms Green49BallWeightProfile.sum_profile
