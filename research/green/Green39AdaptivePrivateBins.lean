import Green39PackedTemplateEquivalence
import Green39CyclicGapLaw

/-! # Private offsets in any adaptively selected cyclic interval subcover -/

open Finset Green39CyclicGapLaw Green39DirectedGapMarks Green39MatchedGapAvoidance
open scoped Classical Pointwise

namespace Green39AdaptivePrivateBins

/-- A spacing pair at the same occupied site can force an entire consecutive
run of offsets into every subtemplate selected after seeing the centre set. -/
theorem forced {p k m b w : ℕ} [NeZero p] (fit : k ≤ p) (small : m < p) (inside : b+w ≤ m)
    (A : {A : Finset (ZMod p) // A.card=k ∧ 0 ∈ A}) (T : Finset (ZMod p))
    (sub : T⊆progression 1 m) (cover : A.1+T=univ) (i : Fin k)
    (left : m-b-1 ≤ (coordinates fit A).1 i)
    (right : b+w-1 ≤ (coordinates fit A).1 (finRotate k i)) :
    ∀ t ∈ Ico b (b+w), (t:ZMod p) ∈ T := by
  intro t ht
  obtain ⟨bt,tb⟩ := mem_Ico.mp ht
  by_contra absent
  have witness := (reads fit A (tb.trans_le inside) small).mpr
    ⟨i,Or.inr ⟨by omega,by omega⟩⟩
  apply witness
  apply eq_univ_of_forall
  intro x
  have represented : x ∈ A.1+T := cover ▸ mem_univ _
  obtain ⟨a,ha,u,hu,e⟩ := mem_add.mp represented
  exact mem_add.mpr ⟨a,ha,u,mem_erase.mpr ⟨fun eq => absent (eq ▸ hu),sub hu⟩,e⟩

theorem inflated {m b w x y : ℕ} (positive : 0 < w) (room : b+w ≤ m) :
    m-b-1 ≤ x ∧ b+w-1 ≤ y ↔ (m+w-1)-(b+w-1)-1 ≤ x ∧ b+w-1 ≤ y := by
  omega

theorem cardinality {p k m w : ℕ} [NeZero p] (fit : k ≤ p) (small : m < p)
    (A : {A : Finset (ZMod p) // A.card=k ∧ 0 ∈ A}) (T : Finset (ZMod p))
    (sub : T⊆progression 1 m) (cover : A.1+T=univ) (D : Finset ℕ)
    (inside : ∀ j ∈ D,j*w+w ≤ m) (success : ∀ j ∈ D, ∃ i : Fin k,
      m-j*w-1 ≤ (coordinates fit A).1 i ∧ j*w+w-1 ≤ (coordinates fit A).1 (finRotate k i)) :
    D.card*w ≤ T.card := by
  let B := fun j : ℕ => Ico (j*w) (j*w+w)
  let V := D.biUnion B
  have dis : (D : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp xi
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp xj
    rcases lt_or_gt_of_ne ne with lt|gt
    · have le := Nat.mul_le_mul_right w (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at le
      omega
    · have le := Nat.mul_le_mul_right w (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at le
      omega
  have size : V.card=D.card*w := by
    dsimp [V]
    rw [card_biUnion dis]
    simp [B]
  have forced' : V.image (Nat.cast : ℕ → ZMod p) ⊆ T := by
    rintro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,bj⟩ := mem_biUnion.mp ht
    obtain ⟨i,left,right⟩ := success j hj
    exact forced fit small (inside j hj) A T sub cover i left right t bj
  have bound (t) (ht : t ∈ V) : t < p := by
    obtain ⟨j,hj,bt⟩ := mem_biUnion.mp ht
    exact ((mem_Ico.mp bt).2.trans_le (inside j hj)).trans small
  have inj : Set.InjOn (Nat.cast : ℕ → ZMod p) V := by
    intro x hx y hy eq
    have cmp := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (bound x hx),ZMod.val_natCast_of_lt (bound y hy)] using cmp
  simpa only [card_image_of_injOn inj,size] using card_le_card forced'

#print axioms forced
#print axioms inflated
#print axioms cardinality

end Green39AdaptivePrivateBins
