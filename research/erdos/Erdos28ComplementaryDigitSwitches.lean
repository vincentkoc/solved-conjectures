import FormalConjectures.ErdosProblems.«28»

/-! Switching the two symbols independently on free coordinates preserves
the sum of two encoded words. Count ordered representations with the
same antidiagonal used by the original Erdős 28 predicate. -/

open Finset AdditiveCombinatorics

namespace Erdos28ComplementaryDigitSwitches

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

def value (weight : ι → α → ℕ) (x : ι → α) : ℕ := ∑ i,weight i (x i)

def mix (T : Finset ι) (x y : ι → α) (i : ι) : α := if i∈T then y i else x i

theorem mix_total (w : ι → α → ℕ) (x y : ι → α) (T : Finset ι) :
    value w (mix T x y)+value w (mix T y x)=value w x+value w y := by
  simp only [value,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈T <;> simp [mix,h,add_comm]

omit [Fintype ι] in
theorem mix_injective (x y : ι → α) (F : Finset ι) (sep : ∀ i∈F,x i≠y i) :
    Set.InjOn (fun T => mix T x y) (F.powerset : Set (Finset ι)) := by
  intro T hT U hU same
  have tF := mem_powerset.mp hT
  have uF := mem_powerset.mp hU
  ext i
  have hi := congrFun same i
  by_cases t : i∈T <;> by_cases u : i∈U <;> simp_all [mix]
  · exact sep i (tF t) hi.symm
  · exact sep i (uF u) hi

theorem representation_cube (w : ι → α → ℕ) (injective : Function.Injective (value w))
    (A : Set ℕ) (P : ι → Finset α) (accept : ∀ x,(∀ i,x i∈P i) → value w x∈A)
    (x y : ι → α) (hx : ∀ i,x i∈P i) (hy : ∀ i,y i∈P i)
    (F : Finset ι) (sep : ∀ i∈F,x i≠y i) :
    2^F.card ≤ sumRep A (value w x+value w y) := by
  classical
  let enc := fun T => (value w (mix T x y),value w (mix T y x))
  have inj : Set.InjOn enc (F.powerset : Set (Finset ι)) := by
    intro T hT U hU h
    exact mix_injective x y F sep hT hU (injective (congrArg Prod.fst h))
  rw [sumRep_def,←card_powerset,←card_image_of_injOn inj]
  apply card_le_card
  intro z hz
  obtain ⟨T,_,rfl⟩ := mem_image.mp hz
  apply mem_filter.mpr
  refine ⟨(by simpa only [enc,Finset.HasAntidiagonal.mem_antidiagonal] using mix_total w x y T),?_,?_⟩
  · apply accept
    intro i
    by_cases hi : i∈T <;> simp [mix,hi,hx,hy]
  · apply accept
    intro i
    by_cases hi : i∈T <;> simp [mix,hi,hx,hy]

end Erdos28ComplementaryDigitSwitches
