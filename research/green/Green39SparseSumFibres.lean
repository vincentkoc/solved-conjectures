import Mathlib

/-! # Bounding covering-map fibres with off-diagonal representation counts -/

open Finset
open scoped Classical Pointwise

namespace Green39SparseSumFibres

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sparse (A : Finset G) (L : ℕ) : Prop :=
  ∀ y : G, (A.offDiag.filter fun v => v.1+v.2=y).card ≤ L

theorem fibre_pairs (A T R : Finset G) (c : G) {L : ℕ} (sp : sparse A L)
    (sub : R⊆T) (reflected : ∀ t ∈ R, c-t∈A) :
    R.card*R.card-R.card ≤ L*(T+T).card := by
  rw [←offDiag_card]
  refine card_le_mul_card_image_of_maps_to (f:=fun p : G×G => p.1+p.2) (t:=T+T) ?_ L ?_
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hv
    exact mem_add.mpr ⟨v.1,sub h₁,v.2,sub h₂,rfl⟩
  · intro y _
    apply le_trans _ (sp (c+c-y))
    apply card_le_card_of_injOn (fun p : G×G => (c-p.1,c-p.2))
    · intro v hv
      obtain ⟨pair,sum⟩ := mem_filter.mp hv
      obtain ⟨h₁,h₂,ne⟩ := mem_offDiag.mp pair
      apply mem_filter.mpr
      exact ⟨mem_offDiag.mpr ⟨reflected _ h₁,reflected _ h₂,fun h => ne (sub_right_inj.mp h)⟩,by change c-v.1+(c-v.2)=c+c-y;rw [←sum];abel⟩
    · intro v _ w _ eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      exact Prod.ext (sub_right_inj.mp a) (sub_right_inj.mp b)

theorem fibre_card (A T R : Finset G) (c : G) {L M : ℕ} (sp : sparse A L)
    (sub : R⊆T) (reflected : ∀ t ∈ R, c-t∈A) (large : L*(T+T).card < M^2) :
    R.card ≤ M := by
  have bound := (fibre_pairs A T R c sp sub reflected).trans_lt large
  by_contra! bad
  have size : M*M ≤ R.card*(R.card-1) := Nat.mul_le_mul bad.le (by omega)
  rw [Nat.mul_sub_one] at size
  nlinarith only [size,bound]

#print axioms fibre_pairs
#print axioms fibre_card

end Green39SparseSumFibres
