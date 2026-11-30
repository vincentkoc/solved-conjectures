import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Converting finitely many atom estimates into a uniform event estimate -/

open scoped Pointwise

open Finset
namespace Green51SlicePoissonHistogram
open scoped Classical BigOperators

theorem finite_mass_comparison {I : Type*} [DecidableEq I] (p q : I→ℝ)
    (pp : ∀ i, 0≤p i) (qp : ∀ i, 0≤q i) (pc : ∀ J : Finset I, ∑ i∈J,p i≤1)
    (qc : ∀ J : Finset I, ∑ i∈J,q i≤1) (K : Finset I) {η δ : ℝ} (pos : 0≤η)
    (close : ∀ i∈K, |p i-q i|≤η) (mass : 1-δ≤∑ i∈K,q i) (J : Finset I) :
    |(∑ i∈J,p i)-(∑ i∈J,q i)|≤δ+2*K.card*η := by
  have partial_bound (T : Finset I) (sub : T⊆K) : |(∑ i∈T,p i)-(∑ i∈T,q i)|≤(K.card:ℝ)*η := by
    rw [←sum_sub_distrib]
    calc _ ≤ ∑ i∈T,|p i-q i| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i∈T,η := sum_le_sum fun i hi => close i (sub hi)
         _ ≤ _ := by simp;exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) pos
  have hk := abs_le.mp (partial_bound K (Subset.rfl))
  have hj := abs_le.mp (partial_bound (J∩K) inter_subset_right)
  have qp' := sum_le_sum_of_subset_of_nonneg (show J∩K⊆J from inter_subset_left) (fun i _ _ => qp i)
  have pp' := sum_le_sum_of_subset_of_nonneg (show J∩K⊆J from inter_subset_left) (fun i _ _ => pp i)
  have un := pc (J∪K)
  have vn := qc (J∪K)
  have ue : (∑ i∈J∪K,p i)+(∑ i∈J∩K,p i)=(∑ i∈J,p i)+(∑ i∈K,p i) := sum_union_inter
  have ve : (∑ i∈J∪K,q i)+(∑ i∈J∩K,q i)=(∑ i∈J,q i)+(∑ i∈K,q i) := sum_union_inter
  rw [abs_le]
  constructor <;> linarith only [hk.1,hk.2,hj.1,hj.2,qp',pp',un,vn,ue,ve,mass,
    mul_nonneg (show 0≤(K.card:ℝ) by positivity) pos]

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.finite_mass_comparison
