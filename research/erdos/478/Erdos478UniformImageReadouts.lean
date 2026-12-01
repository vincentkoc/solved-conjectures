import Erdos478FiniteMaskTailBounds

/-! A mask drawn once on an ambient population restricts to the same
Bernoulli law on every queried interval, even for overlapping queries. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem mask_project (V I : Finset α) (s : ℝ) (f : Finset α → ℝ) :
    weighted V s (fun J ↦ f (J∩I))=weighted (V∩I) s f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [weighted,IndexRestrictions.subsetWeight]
  | insert i V fresh ih =>
    rw [mask_insert fresh,ih]
    by_cases hi : i∈I
    · have eq (J : Finset α) : insert i J∩I=insert i (J∩I) := by ext j;simp;grind
      simp_rw [eq]
      rw [ih (fun J ↦ f (insert i J)),mask_insert (fun h ↦ fresh (mem_inter.mp h).1)]
    · have eq (J : Finset α) : insert i J∩I=J∩I := by ext j;simp;grind
      simp_rw [eq,ih]
      ring

theorem chance_project {I V : Finset α} (sub : I⊆V) (s : ℝ) (P : Finset α → Prop) :
    chance V s (fun J ↦ P (J∩I))=chance I s P := by
  simpa only [chance,inter_eq_right.mpr sub] using mask_project V I s (fun J ↦ if P J then 1 else 0)

omit [DecidableEq α] in
theorem finite_union {β : Type*} (V : Finset α) (T : Finset β) {s : ℝ} (s0 : 0≤s) (s1 : s≤1)
    (P : β → Finset α → Prop) :
    chance V s (fun J ↦ ∃ i∈T,P i J)≤∑ i∈T,chance V s (P i) := by
  unfold chance
  rw [←mask_sum]
  apply weighted_mono V s0 s1
  intro J _
  split_ifs with h
  · obtain ⟨i,hi,hp⟩ := h
    exact (show (1:ℝ)=(if P i J then 1 else 0) by rw [if_pos hp]).trans_le
      (single_le_sum (fun j _ ↦ show (0:ℝ)≤(if P j J then 1 else 0) by split_ifs <;> norm_num) hi)
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem mean_size (V : Finset α) (s : ℝ) :
    weighted V s (fun J ↦ (J.card:ℝ))=V.card*s := by
  induction V using Finset.induction_on with
  | empty => simp [weighted,IndexRestrictions.subsetWeight]
  | insert i V fresh ih =>
    have shift : weighted V s (fun J ↦ ((insert i J).card:ℝ))=weighted V s (fun J ↦ (J.card:ℝ))+1 := by
      calc
        _ = weighted V s (fun J ↦ (J.card:ℝ)+1) := mask_congr V s fun J sub ↦ by rw [card_insert_of_notMem (fun h ↦ fresh (sub h)),Nat.cast_add,Nat.cast_one]
        _ = weighted V s (fun J ↦ (J.card:ℝ))+weighted V s (fun _ ↦ 1) := by simp only [weighted,mul_add,sum_add_distrib]
        _ = _ := by rw [mask_const]
    rw [mask_insert fresh,shift,ih,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    ring

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.mask_project
#print axioms Erdos478.ThinnedImages.chance_project
#print axioms Erdos478.ThinnedImages.finite_union
#print axioms Erdos478.ThinnedImages.mean_size
