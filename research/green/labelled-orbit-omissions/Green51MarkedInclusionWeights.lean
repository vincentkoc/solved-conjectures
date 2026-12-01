import Green51MarkedSubsetSieve

/-! # Label weights in the inclusion probabilities of larger subsets -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α : Type*}

noncomputable def markWeight (A : Finset (Finset α)) (R : Finset α) : ℝ :=
  ((A.filter (· ⊆ R)).card : ℝ)

theorem mark_weight_sum (A : Finset (Finset α)) (R : Finset α) :
    markWeight A R = ∑ S∈A,if S⊆R then (1:ℝ) else 0 := by
  classical
  rw [←sum_filter]
  simp [markWeight]

theorem mark_weight_bound {A : Finset (Finset α)} {b : ℕ} (sizes : ∀ S∈A,S.card=b)
    (R : Finset α) : 0≤markWeight A R ∧ markWeight A R≤(R.card.choose b:ℝ) := by
  classical
  have sub : A.filter (· ⊆ R) ⊆ R.powersetCard b := by
    intro S h
    exact mem_powersetCard.mpr ⟨(mem_filter.mp h).2,sizes S (mem_filter.mp h).1⟩
  have le := card_le_card sub
  rw [card_powersetCard] at le
  unfold markWeight
  exact ⟨by positivity,by exact_mod_cast le⟩

theorem extensions_ambient (S Y D : Finset α) (sub : Y⊆D) (j : ℕ) :
    extensions S Y j = ∑ R∈D.powersetCard (S.card+j),
      (if S⊆R then (1:ℝ) else 0)*(if R⊆Y then (1:ℝ) else 0) := by
  classical
  have sets : (D.powersetCard (S.card+j)).filter (· ⊆ Y)=Y.powersetCard (S.card+j) := by
    ext R
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
  have term (R : Finset α) :
      (if S⊆R then (1:ℝ) else 0)*(if R⊆Y then (1:ℝ) else 0)=
        if R⊆Y then (if S⊆R then (1:ℝ) else 0) else 0 := by
    split_ifs <;> norm_num
  simp_rw [term]
  rw [←sum_filter,sets,←sum_filter]
  simp [extensions]

noncomputable def layerMass (D : Finset α) (A : Finset (Finset α)) (r : ℕ)
    (mass : Finset α → ℝ) : ℝ :=
  ∑ R∈D.powersetCard r,markWeight A R*mass R

theorem extension_layer (A : Finset (Finset α)) (Y D : Finset α) (sub : Y ⊆ D)
    (b j : ℕ) (sizes : ∀ S∈A,S.card=b) :
    (∑ S∈A,extensions S Y j)=layerMass D A (b+j) (fun R => if R⊆Y then 1 else 0) := by
  classical
  calc
    _ = ∑ S∈A,∑ R∈D.powersetCard (b+j),
        (if S⊆R then (1:ℝ) else 0)*(if R⊆Y then 1 else 0) := by
          apply sum_congr rfl
          intro S hs
          simpa only [sizes S hs] using extensions_ambient S Y D sub j
    _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro R _
          rw [mark_weight_sum,sum_mul]

theorem layer_difference (D : Finset α) (A : Finset (Finset α)) (b r : ℕ)
    (sizes : ∀ S∈A,S.card=b) (f g : Finset α → ℝ) :
    |layerMass D A r f-layerMass D A r g| ≤
      (r.choose b:ℝ)*∑ R∈D.powersetCard r,|f R-g R| := by
  classical
  simp only [layerMass,←sum_sub_distrib,←mul_sub,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro R hR
  obtain ⟨nn,le⟩ := mark_weight_bound sizes R
  rw [abs_mul,abs_of_nonneg nn]
  rw [(mem_powersetCard.mp hR).2] at le
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.markWeight
#print axioms Green51LabelledOmissions.mark_weight_sum
#print axioms Green51LabelledOmissions.mark_weight_bound
#print axioms Green51LabelledOmissions.extensions_ambient
#print axioms Green51LabelledOmissions.layerMass
#print axioms Green51LabelledOmissions.extension_layer
#print axioms Green51LabelledOmissions.layer_difference
