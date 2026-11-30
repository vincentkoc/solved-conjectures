import Mathlib

/-! # Empty output bins of a uniformly chosen function -/

open scoped Pointwise

open Finset
namespace Green51TypicalGraphDoubles
open scoped Classical
variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq Y]

noncomputable def misses (f : I → Y) : Finset Y :=
  univ.filter fun y => ∀ i, f i≠y

noncomputable def avoiding (I : Type*) [Fintype I] (T : Finset Y) : Finset (I → Y) :=
  univ.filter fun f => ∀ i, f i∉T

theorem avoiding_card (T : Finset Y) : (avoiding I T).card=(Fintype.card Y-T.card)^Fintype.card I := by
  classical
  let E : ↥(avoiding I T) ≃ (I → ↥(univ \ T)) :=
    { toFun := fun f i => ⟨f.val i,mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp f.property).2 i⟩⟩
      invFun := fun g => ⟨fun i => (g i).val,mem_filter.mpr ⟨mem_univ _,fun i => (mem_sdiff.mp (g i).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [card_sdiff_of_subset (subset_univ T)] using Fintype.card_congr E

theorem missing_mean : (∑ f : I → Y, (misses f).card) =
    Fintype.card Y * (Fintype.card Y-1)^Fintype.card I := by
  classical
  have transpose : (∑ f : I → Y, (misses f).card) = ∑ y : Y, (avoiding I {y}).card := by
    simp only [misses,avoiding,Finset.card_filter,mem_singleton]
    rw [sum_comm]
  rw [transpose]
  simp [avoiding_card]

theorem missing_second : (∑ f : I → Y, (misses f).card^2) =
    Fintype.card Y * ((Fintype.card Y-1)^Fintype.card I +
      (Fintype.card Y-1)*(Fintype.card Y-2)^Fintype.card I) := by
  classical
  have expand (f : I → Y) : (misses f).card^2 =
      ∑ y : Y, ∑ z : Y, if (∀ i, f i∉({y,z}:Finset Y)) then 1 else 0 := by
    change (univ.filter fun y => ∀ i, f i≠y).card^2 = _
    rw [pow_two,Finset.card_filter,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases a : ∀ i, f i≠y
    · by_cases b : ∀ i, f i≠z
      · have both : ∀ i, f i∉({y,z}:Finset Y) := fun i => by simp [a i,b i]
        simp [a,b,both]
      · have both : ¬∀ i, f i∉({y,z}:Finset Y) := fun h => b (fun i eq => h i (by simp [eq]))
        simp [a,b,both]
    · have both : ¬∀ i, f i∉({y,z}:Finset Y) := fun h => a (fun i eq => h i (by simp [eq]))
      simp only [if_neg a,if_neg both,zero_mul]
  calc
    _ = ∑ y : Y, ∑ z : Y, (avoiding I {y,z}).card := by
      simp_rw [expand]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      simp only [avoiding,Finset.card_filter]
    _ = ∑ _y : Y, ((Fintype.card Y-1)^Fintype.card I +
          (Fintype.card Y-1)*(Fintype.card Y-2)^Fintype.card I) := by
      apply sum_congr rfl
      intro y _
      rw [← sum_erase_add _ _ (mem_univ y)]
      have distinct : ∑ z ∈ univ.erase y, (avoiding I {y,z}).card =
          (Fintype.card Y-1)*(Fintype.card Y-2)^Fintype.card I := by
        calc
          _ = ∑ _z ∈ univ.erase y, (Fintype.card Y-2)^Fintype.card I := by
            apply sum_congr rfl
            intro z hz
            simp [avoiding_card,Ne.symm (ne_of_mem_erase hz)]
          _ = _ := by simp [card_erase_of_mem]
      rw [distinct]
      simp [avoiding_card,Nat.add_comm]
    _ = _ := by simp

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.misses
#print axioms Green51TypicalGraphDoubles.avoiding
#print axioms Green51TypicalGraphDoubles.avoiding_card
#print axioms Green51TypicalGraphDoubles.missing_mean
#print axioms Green51TypicalGraphDoubles.missing_second
