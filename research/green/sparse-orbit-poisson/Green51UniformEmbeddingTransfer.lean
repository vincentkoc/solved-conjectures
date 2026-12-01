import Green51UniformPoissonInversion

/-! # Uniform event probabilities after restricting a finite sample space -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical

namespace Green51SparseOrbitCounts

noncomputable def sampleCount {X : Type*} [Fintype X] (P : X → Prop) : ℕ :=
  ∑ x,if P x then 1 else 0

theorem count_filter {X : Type*} [Fintype X] (P : X → Prop) :
    sampleCount P=(univ.filter P).card := by
  classical
  rw [sampleCount,card_filter]

theorem count_complement {X : Type*} [Fintype X] (P : X → Prop) :
    sampleCount P+sampleCount (fun x => ¬P x)=Fintype.card X := by
  unfold sampleCount
  rw [←sum_add_distrib]
  calc
    _ = ∑ _ : X,(1:ℕ) := by
      apply sum_congr rfl
      intro x _
      by_cases h : P x <;> simp [h]
    _ = _ := by simp

theorem event_card {X : Type*} [Fintype X] (P : X → Prop) :
    event_mean P=(sampleCount P:ℝ)/Fintype.card X := by
  classical
  unfold event_mean finite_mean sampleCount
  push_cast
  rfl

theorem scalar_transfer {a b s t : ℝ} (ha : 0 < a) (ab : a≤b) (s0 : 0≤s)
    (sa : s≤a) (st : s≤t) (rest : a+t≤b+s) :
    |s/a-t/b|≤1-a/b := by
  have hb := lt_of_lt_of_le ha ab
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) s0,
      mul_nonneg ha.le (sub_nonneg.mpr rest)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr sa),
      mul_nonneg ha.le (sub_nonneg.mpr st)]

theorem event_embedding {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] (f : X ↪ Y)
    (P : Y → Prop) : |event_mean (fun x => P (f x))-event_mean P|≤
      1-(Fintype.card X:ℝ)/Fintype.card Y := by
  classical
  have monotone (R : Y → Prop) : sampleCount (fun x : X => R (f x))≤sampleCount R := by
    rw [count_filter,count_filter,←card_image_of_injective _ f.injective]
    apply card_le_card
    exact image_subset_iff.mpr (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  have one := monotone P
  have two := monotone (fun y => ¬P y)
  have hx := count_complement (fun x : X => P (f x))
  have hy := count_complement P
  rw [event_card,event_card]
  apply scalar_transfer
  · exact_mod_cast Fintype.card_pos (α:=X)
  · exact_mod_cast Fintype.card_le_of_injective f f.injective
  · positivity
  · rw [count_filter]
    exact_mod_cast card_le_univ _
  · exact_mod_cast one
  · exact_mod_cast (show Fintype.card X+sampleCount P≤
      Fintype.card Y+sampleCount (fun x : X => P (f x)) by omega)

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.sampleCount
#print axioms Green51SparseOrbitCounts.count_filter
#print axioms Green51SparseOrbitCounts.count_complement
#print axioms Green51SparseOrbitCounts.event_card
#print axioms Green51SparseOrbitCounts.scalar_transfer
#print axioms Green51SparseOrbitCounts.event_embedding
