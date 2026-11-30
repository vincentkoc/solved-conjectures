import Green32GapTestMoments

/-! # A finite lower bound on the exact sample-size slice -/

namespace Green32WindowSliceVariance

open Finset
open scoped Classical

variable {ι G : Type*} [DecidableEq G]

noncomputable def avoiding (U : Finset G) (k : ℕ) (W : Finset G) :=
  (U \ W).powersetCard k

noncomputable def hit (U : Finset G) (k : ℕ) (I : Finset ι) (W : ι → Finset G) :=
  I.biUnion (fun i => avoiding U k (W i))

theorem membership (U W A : Finset G) (k : ℕ) :
    A ∈ avoiding U k W ↔ A⊆U ∧ A.card=k ∧ Disjoint A W := by
  rw [avoiding,mem_powersetCard]
  constructor
  · rintro ⟨sub,sz⟩
    exact ⟨sub.trans sdiff_subset,sz,disjoint_left.mpr (fun x hx => (mem_sdiff.mp (sub hx)).2)⟩
  · rintro ⟨sub,sz,dis⟩
    exact ⟨fun x hx => mem_sdiff.mpr ⟨sub hx,disjoint_left.mp dis hx⟩,sz⟩

theorem pair (U A B : Finset G) (k : ℕ) :
    avoiding U k A ∩ avoiding U k B = avoiding U k (A∪B) := by
  ext x
  simp only [mem_inter,membership,disjoint_union_right]
  tauto

theorem finite (U : Finset G) (k : ℕ) (I : Finset ι) (W : ι → Finset G) {L H : ℕ}
    (inside : ∀ i∈I,W i⊆U) (lengths : ∀ i∈I,(W i).card=L)
    (overlap : ∀ i∈I,∀ j∈I,i≠j → (W i ∩ W j).card ≤ H) :
    let A := (U.card-L).choose k
    let B := (U.card-(2*L-H)).choose k
    (I.card*A)^2 ≤ (hit U k I W).card*(I.card*A+I.card*(I.card-1)*B) := by
  apply Green32GapTestMoments.profile
  · intro i hi; simp [avoiding,card_sdiff_of_subset (inside i hi),lengths i hi]
  · intro i hi j hj ne
    rw [pair,avoiding,card_powersetCard,card_sdiff_of_subset (union_subset (inside i hi) (inside j hj))]
    have hh := card_inter_add_card_union (W i) (W j)
    rw [lengths i hi,lengths j hj] at hh
    have h := overlap i hi j hj ne
    apply Nat.choose_le_choose; omega

noncomputable def proportion (U : Finset G) (k : ℕ) (I : Finset ι) (W : ι → Finset G) : ℝ :=
  (hit U k I W).card / (U.card.choose k : ℝ)

theorem relative (U : Finset G) (k : ℕ) (I : Finset ι) (W : ι → Finset G) {L H : ℕ}
    (room : L+k ≤ U.card) (nonempty : I.Nonempty)
    (inside : ∀ i∈I,W i⊆U) (lengths : ∀ i∈I,(W i).card=L)
    (overlap : ∀ i∈I,∀ j∈I,i≠j → (W i ∩ W j).card ≤ H) :
    let q : ℝ := ((U.card-L).choose k : ℝ)/(U.card.choose k)
    let z : ℝ := ((U.card-(2*L-H)).choose k : ℝ)/(U.card.choose k)
    1 ≤ proportion U k I W*(1/(I.card*q) + z/q^2) := by
  intro q z
  let A : ℝ := (U.card-L).choose k
  let B : ℝ := (U.card-(2*L-H)).choose k
  let C : ℝ := U.card.choose k
  have apos : 0 < A := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have cpos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ipos : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have h := finite U k I W inside lengths overlap
  have m : (I.card-1)*((U.card-(2*L-H)).choose k) ≤ I.card*((U.card-(2*L-H)).choose k) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hn : (I.card*(U.card-L).choose k)^2 ≤ (hit U k I W).card *
      (I.card*(U.card-L).choose k+I.card^2*(U.card-(2*L-H)).choose k) := by
    apply h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
    simpa [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_left I.card m
  have bound : ((I.card:ℝ)*A)^2 ≤ ((hit U k I W).card:ℝ)*((I.card:ℝ)*A+(I.card:ℝ)^2*B) := by
    dsimp [A,B]; exact_mod_cast hn
  change 1 ≤ ((hit U k I W).card/C) * (1/(I.card*(A/C))+(B/C)/(A/C)^2)
  field_simp [apos.ne',cpos.ne',ipos.ne']
  apply (mul_le_mul_iff_right₀ ipos).mp
  nlinarith only [bound]

end Green32WindowSliceVariance

#print axioms Green32WindowSliceVariance.finite
#print axioms Green32WindowSliceVariance.relative
