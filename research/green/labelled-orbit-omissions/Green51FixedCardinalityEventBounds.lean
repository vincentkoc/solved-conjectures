import Green51MarkedSampleBounds

/-! # Finite bounds uniform over events on one cardinality layer -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α X X' : Type*} [Fintype X] [Fintype X']

noncomputable def orderDifference (D : Finset α) (r : ℕ) (f g : Finset α → ℝ) : ℝ :=
  ∑ R∈D.powersetCard r,|f R-g R|

noncomputable def orderMoment (Y : X → Finset α) (r : ℕ) : ℝ :=
  finite_mean (fun x => ((Y x).card.choose r:ℝ))

theorem inclusion_nonneg (Y : X → Finset α) (R : Finset α) : 0 ≤ inclusion Y R := by
  unfold inclusion event_mean finite_mean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x _
  split_ifs <;> norm_num

theorem mark_moment_bound (D : Finset α) (A : Finset (Finset α)) (b r : ℕ) (Y : X → Finset α)
    (sub : ∀ x,Y x⊆D) (sizes : ∀ S∈A,S.card=b) :
    layerMass D A r (inclusion Y) ≤ (r.choose b:ℝ)*orderMoment Y r := by
  classical
  rw [orderMoment,subset_moment D Y sub r,mul_sum]
  apply sum_le_sum
  intro R hR
  change markWeight A R*inclusion Y R ≤ _*inclusion Y R
  have h := (mark_weight_bound sizes R).2
  rw [(mem_powersetCard.mp hR).2] at h
  exact mul_le_mul_of_nonneg_right h (inclusion_nonneg Y R)

theorem partial_difference (D : Finset α) (A : Finset (Finset α)) (b k : ℕ)
    (sizes : ∀ S∈A,S.card=b) (f g : Finset α → ℝ) :
    |lawPartial D A b k f-lawPartial D A b k g| ≤
      ∑ j∈range (k+1),((b+j).choose b:ℝ)*orderDifference D (b+j) f g := by
  unfold lawPartial
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul,abs_pow]
  norm_num only [abs_neg,abs_one,one_pow,one_mul]
  exact layer_difference D A b (b+j) sizes f g

theorem family_difference (D : Finset α) (A : Finset (Finset α)) (b k : ℕ)
    (Y : X → Finset α) (Z : X' → Finset α) (subY : ∀ x,Y x⊆D) (subZ : ∀ x,Z x⊆D)
    (sizes : ∀ S∈A,S.card=b) :
    |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)| ≤
      (∑ j∈range (2*k+1),((b+j).choose b:ℝ)*orderDifference D (b+j) (inclusion Y) (inclusion Z))+
        ((b+(2*k+1)).choose b:ℝ)*(orderMoment Y (b+(2*k+1))+orderMoment Z (b+(2*k+1))) := by
  obtain hY := (even_remainder D A b k Y subY sizes).trans
    (mark_moment_bound D A b _ Y subY sizes)
  obtain hZ := (even_remainder D A b k Z subZ sizes).trans
    (mark_moment_bound D A b _ Z subZ sizes)
  obtain hP := partial_difference D A b (2*k) sizes (inclusion Y) (inclusion Z)
  rw [abs_le] at hY hZ hP ⊢
  rw [mul_add]
  constructor <;> linarith

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.orderDifference
#print axioms Green51LabelledOmissions.orderMoment
#print axioms Green51LabelledOmissions.inclusion_nonneg
#print axioms Green51LabelledOmissions.mark_moment_bound
#print axioms Green51LabelledOmissions.partial_difference
#print axioms Green51LabelledOmissions.family_difference
