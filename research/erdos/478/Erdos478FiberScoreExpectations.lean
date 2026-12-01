import Erdos478PopulationMaskProducts
import Erdos478SparseMaskReadout

/-! The mean observed frequency score is the extrapolating polynomial
evaluated at the exact full-population missing probability of that fiber. -/
namespace Erdos478.ThinnedImages
open Finset Polynomial SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem fiber_generating (V : Finset α) (s z : ℝ) (P : α → Prop) [DecidablePred P] :
    weighted V s (fun J ↦ z^(J.filter P).card)=(1-s+s*z)^(V.filter P).card := by
  induction V using Finset.induction_on with
  | empty => simp [weighted,IndexRestrictions.subsetWeight]
  | insert i V fresh ih =>
    rw [mask_insert fresh]
    by_cases yes : P i
    · rw [filter_insert,if_pos yes,card_insert_of_notMem (fun h ↦ fresh (mem_filter.mp h).1),pow_succ]
      have eq : weighted V s (fun J ↦ z^((insert i J).filter P).card)=
          z*weighted V s (fun J ↦ z^(J.filter P).card) := by
        rw [←mask_scale]
        apply mask_congr
        intro J sub
        rw [filter_insert,if_pos yes,card_insert_of_notMem (fun h ↦ fresh (sub (mem_filter.mp h).1)),pow_succ,mul_comm]
      rw [eq,ih]
      ring
    · rw [filter_insert,if_neg yes]
      simp_rw [filter_insert,if_neg yes,ih]
      ring

omit [DecidableEq β] in
theorem expected_score (V : Finset α) (s q : ℝ) (sp : s≠0) (T : ℝ[X]) (P : α → Prop) [DecidablePred P] :
    weighted V s (fun J ↦ score T q s (J.filter P).card)=1-T.eval (q^(V.filter P).card) := by
  unfold score
  rw [mask_sub,mask_const,mask_sum,eval_eq_sum,sum_def]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mask_scale,fiber_generating]
  have eq : 1-s+s*escapeBase q s j=q^j := by dsimp [escapeBase];field_simp;ring
  rw [eq,←pow_mul,←pow_mul,Nat.mul_comm]

noncomputable def estimate (f : α → β) (T : ℝ[X]) (q s : ℝ) (J : Finset α) :=
  ∑ y∈J.image f,score T q s (J.filter (fun i ↦ f i=y)).card

omit [DecidableEq α] in
theorem estimate_on {V J : Finset α} (sub : J⊆V) (f : α → β) {T : ℝ[X]} (one : T.eval 1=1) (q s : ℝ) :
    estimate f T q s J=∑ y∈V.image f,score T q s (J.filter (fun i ↦ f i=y)).card := by
  apply sum_subset (image_subset_image sub)
  intro y _ absent
  have eq : J.filter (fun i ↦ f i=y)=∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun i hi hit ↦ absent (mem_image.mpr ⟨i,hi,hit⟩)
  rw [eq,card_empty,score_zero one]

theorem expected_estimate (V : Finset α) (f : α → β) (s q : ℝ) (sp : s≠0) {T : ℝ[X]} (one : T.eval 1=1) :
    weighted V s (estimate f T q s)=∑ y∈V.image f,(1-T.eval (q^(V.filter (fun i ↦ f i=y)).card)) := by
  rw [mask_congr V s (fun J sub ↦ estimate_on sub f one q s),mask_sum]
  exact sum_congr rfl fun y _ ↦ expected_score V s q sp T _

theorem bias (V : Finset α) (f : α → β) {s : ℝ} (sp : s≠0) {k : ℕ} (pos : 0<k) (m : ℕ) :
    |weighted V s (estimate f (cutoff k m) (mesh k) s)-(V.image f).card|≤(V.image f).card*(1/2:ℝ)^m := by
  rw [expected_estimate V f s _ sp (cutoff_one k m),sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_sub_cancel_left,abs_neg]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y∈V.image f,(1/2:ℝ)^m := sum_le_sum fun y hy ↦ by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact suppress_occupied pos m (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    _ = _ := by simp

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.fiber_generating
#print axioms Erdos478.ThinnedImages.expected_score
#print axioms Erdos478.ThinnedImages.estimate
#print axioms Erdos478.ThinnedImages.estimate_on
#print axioms Erdos478.ThinnedImages.expected_estimate
#print axioms Erdos478.ThinnedImages.bias
