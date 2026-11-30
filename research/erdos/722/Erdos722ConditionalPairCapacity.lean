import Erdos722RegularPairWitnesses
import Erdos722PinnedPermutationCounts

/-! Completion counts for disjoint block pairs after fixing point labels. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking
open scoped Classical
noncomputable section

theorem pinned_completion_power {v h q : ℕ} (room : 2*(h+q)≤v) :
    v^q*(v-h-q).factorial≤2^q*(v-h).factorial := by
  have power : v^q≤2^q*(v-h).descFactorial q := calc
    v^q≤(2*(v-h+1-q))^q := Nat.pow_le_pow_left (by omega) _
    _≤2^q*(v-h).descFactorial q := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
  calc
    _≤(2^q*(v-h).descFactorial q)*(v-h-q).factorial := Nat.mul_le_mul_right _ power
    _=2^q*((v-h-q).factorial*(v-h).descFactorial q) := by ac_rfl
    _=_ := by rw [Nat.factorial_mul_descFactorial (by omega : q≤v-h)]

theorem disjoint_pair_exposure {X : Type*} [DecidableEq X] (U : Finset X) {A B : Finset X}
    (disj : Disjoint A B) :
    (U∪A∪B).card+(A∩U).card+(B∩U).card=U.card+A.card+B.card := by
  have disj' : Disjoint (A∩U) (B∩U) :=
    disjoint_of_subset_right inter_subset_left (disjoint_of_subset_left inter_subset_left disj)
  have eq := card_union_add_card_inter (A∪B) U
  rw [union_inter_distrib_right,card_union_of_disjoint disj',card_union_of_disjoint disj] at eq
  rw [union_assoc,union_comm U]
  omega

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The exponent counts both free matching choices and any saving retained for the source census. -/
theorem scaled_conditional_translate_count {U A B : Finset G} (disj : Disjoint A B)
    (same : A.card=B.card) {d : ℕ}
    (fits : d+matchingDimension A.card (A∩U).card (B∩U).card≤2*A.card-(A∩U).card-(B∩U).card)
    (room : 2*(U.card+2*A.card)≤Fintype.card G) (g : Perm G) (V : Finset (Perm G))
    (fixed : V⊆pinnedFibre U g)
    (hit : ∀ h∈V,∃ a : G,translateMatch A B (Equiv.mulRight a) h) :
    (Fintype.card G)^d*V.card≤(A.card.factorial*2^(2*A.card))*(pinnedFibre U g).card := by
  let v := Fintype.card G
  let q := 2*A.card-(A∩U).card-(B∩U).card
  have ha : (A∩U).card≤A.card := card_le_card inter_subset_left
  have hb : (B∩U).card≤B.card := card_le_card inter_subset_left
  have exp := disjoint_pair_exposure U disj
  have total : (U∪A∪B).card=U.card+q := by dsimp [q]; omega
  have cap : q≤2*A.card := by dsimp [q]; omega
  have rc : 2*(U.card+q)≤v := by dsimp [v]; omega
  have out := conditional_translate_count same V (fun h hh j hj x hx =>
    ((mem_filter.mp (fixed hh)).2 x hx).trans ((mem_filter.mp (fixed hj)).2 x hx).symm) hit
  have pos : 0<v := Fintype.card_pos
  rw [pinned_fibre_card]
  calc
    v^d*V.card≤v^d*(A.card.factorial*(v^(matchingDimension A.card (A∩U).card (B∩U).card)*
        (v-(U∪A∪B).card).factorial)) := Nat.mul_le_mul_left _ out
    _=A.card.factorial*(v^(d+matchingDimension A.card (A∩U).card (B∩U).card)*
        (v-U.card-q).factorial) := by rw [total,Nat.sub_add_eq,pow_add]; ac_rfl
    _≤A.card.factorial*(v^q*(v-U.card-q).factorial) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos fits))
    _≤A.card.factorial*(2^q*(v-U.card).factorial) := Nat.mul_le_mul_left _ (pinned_completion_power rc)
    _≤(A.card.factorial*2^(2*A.card))*(v-U.card).factorial := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cap))

/-- For odd block size a touched pair saves one power, unless both blocks were fully exposed. -/
theorem odd_conditional_translate_count {r : ℕ} (rank : 0<r) {U A B : Finset G}
    (disj : Disjoint A B) (size : A.card=2*r+1) (same : A.card=B.card)
    (room : 2*(U.card+2*A.card)≤Fintype.card G) (g : Perm G) (V : Finset (Perm G))
    (fixed : V⊆pinnedFibre U g) (hit : ∀ h∈V,∃ a : G,translateMatch A B (Equiv.mulRight a) h) :
    (Fintype.card G)^((r-(A∩U).card)+(r-(B∩U).card)+
      (if 0<(A∩U).card+(B∩U).card ∧ ((A∩U).card<A.card ∨ (B∩U).card<B.card) then 1 else 0))*
      V.card≤(A.card.factorial*2^(2*A.card))*(pinnedFibre U g).card := by
  apply scaled_conditional_translate_count disj same _ room g V fixed hit
  have ha : (A∩U).card≤2*r+1 := (card_le_card inter_subset_left).trans_eq size
  have hb : (B∩U).card≤2*r+1 := (card_le_card inter_subset_left).trans_eq (same.symm.trans size)
  split
  · next h =>
      have gain := dimension_touched rank ha hb h.1 (by simpa only [←same,size] using h.2)
      rw [size]
      omega
  · have bal := dimension_balance ha hb
    rw [size]
    omega

#print axioms pinned_completion_power
#print axioms disjoint_pair_exposure
#print axioms scaled_conditional_translate_count
#print axioms odd_conditional_translate_count
end
end Erdos722.OddRegularPoisson
