import Green51ParallelRepairIncidences

/-! # Selecting one representation from a shared set and a private translate -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem split_pair {A B : Finset K} (full : A+B=univ) (s : Kˣ) (t x : K) :
    ∃ a ∈ A,∃ b ∈ B,(s : K)*a+(t+(s : K)*b)=x := by
  obtain ⟨a,ha,b,hb,add⟩ := mem_add.mp
    (show (x-t)/(s : K) ∈ A+B by rw [full];exact mem_univ _)
  refine ⟨a,ha,b,hb,?_⟩
  have eq : (s : K)*(a+b)=x-t := by rw [add,mul_div_cancel₀ _ s.ne_zero]
  linear_combination eq

noncomputable def leftValue {A B : Finset K} (full : A+B=univ) (s : Kˣ) (t x : K) : K :=
  (s : K)*(split_pair full s t x).choose

theorem left_data {A B : Finset K} (full : A+B=univ) (s : Kˣ) (t x : K) :
    ∃ a ∈ A,(s : K)*a=leftValue full s t x := by
  exact ⟨_,(split_pair full s t x).choose_spec.1,rfl⟩

theorem right_data {A B : Finset K} (full : A+B=univ) (s : Kˣ) (t x : K) :
    ∃ b ∈ B,t+(s : K)*b=x-leftValue full s t x := by
  obtain ⟨b,hb,h⟩ := (split_pair full s t x).choose_spec.2
  change leftValue full s t x+(t+(s : K)*b)=x at h
  refine ⟨b,hb,?_⟩
  calc _ = (leftValue full s t x+(t+(s : K)*b))-leftValue full s t x := by abel
       _ = _ := congrArg (fun y => y-leftValue full s t x) h

theorem unit_events (C : Finset K) {z : K} (nz : z≠0) :
    (univ.filter fun s : Kˣ => ∃ b ∈ C,(s : K)*b=z).card ≤ C.card := by
  classical
  let choices := univ.filter fun s : K => ∃ b ∈ C,s*b=z
  have subset : (univ.filter fun s : Kˣ => ∃ b ∈ C,(s : K)*b=z).card ≤ choices.card :=
    card_le_card_of_injOn (fun s : Kˣ => (s : K))
      (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h => Units.ext h)
  exact subset.trans (scalar_choices (AddMonoidHom.id K) Function.injective_id C nz)

end Green51SharedLines

#print axioms Green51SharedLines.split_pair
#print axioms Green51SharedLines.left_data
#print axioms Green51SharedLines.right_data
#print axioms Green51SharedLines.unit_events
