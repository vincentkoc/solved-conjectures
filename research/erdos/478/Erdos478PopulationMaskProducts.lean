import Erdos478ThinnedSubsetObservables
import Mathlib.Tactic

/-! Elementary expectation identities for a Bernoulli mask on a finite
population. All probabilities are explicit weighted sums over its subsets. -/
namespace Erdos478.ThinnedImages
open Finset IndexRestrictions SampledRepeats
variable {α : Type*} [DecidableEq α]

theorem mask_insert {i : α} {V : Finset α} (fresh : i∉V) (s : ℝ) (f : Finset α → ℝ) :
    weighted (insert i V) s f=(1-s)*weighted V s f+s*weighted V s (fun J ↦ f (insert i J)) := by
  unfold weighted
  rw [sum_powerset_insert fresh,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro J hJ
    have sub := card_le_card (mem_powerset.mp hJ)
    simp only [subsetWeight,card_insert_of_notMem fresh,show V.card+1-J.card=V.card-J.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro J hJ
    have nj := fun h ↦ fresh ((mem_powerset.mp hJ) h)
    simp only [subsetWeight,card_insert_of_notMem fresh,card_insert_of_notMem nj,Nat.add_sub_add_right,pow_succ]
    ring

theorem mask_const (V : Finset α) (s c : ℝ) : weighted V s (fun _ ↦ c)=c := by
  induction V using Finset.induction_on with
  | empty => simp [weighted,subsetWeight]
  | insert i V fresh ih => rw [mask_insert fresh,ih];ring

omit [DecidableEq α]

theorem mask_sum {β : Type*} (V : Finset α) (s : ℝ) (T : Finset β) (f : β → Finset α → ℝ) :
    weighted V s (fun J ↦ ∑ b∈T,f b J)=∑ b∈T,weighted V s (f b) := by
  unfold weighted
  simp only [mul_sum]
  exact sum_comm

theorem mask_sub (V : Finset α) (s : ℝ) (f g : Finset α → ℝ) :
    weighted V s (fun J ↦ f J-g J)=weighted V s f-weighted V s g := by
  simp only [weighted,mul_sub,sum_sub_distrib]

theorem mask_scale (V : Finset α) (s c : ℝ) (f : Finset α → ℝ) :
    weighted V s (fun J ↦ c*f J)=c*weighted V s f := by
  unfold weighted
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem mask_congr (V : Finset α) (s : ℝ) {f g : Finset α → ℝ} (h : ∀ J⊆V,f J=g J) :
    weighted V s f=weighted V s g := sum_congr rfl fun J hJ ↦ congrArg (_*·) (h J (mem_powerset.mp hJ))

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.mask_insert
#print axioms Erdos478.ThinnedImages.mask_const
#print axioms Erdos478.ThinnedImages.mask_sum
#print axioms Erdos478.ThinnedImages.mask_sub
#print axioms Erdos478.ThinnedImages.mask_scale
#print axioms Erdos478.ThinnedImages.mask_congr
