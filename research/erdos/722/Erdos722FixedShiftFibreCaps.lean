import Erdos722ConditionalPairCapacity
import Erdos722InvolutionPairDimensions

/-! A prescribed shift has no free choice after the matching is fixed,
including when no matched pair has both endpoints in the exposed set. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem prescribed_completion_count {U A B : Finset G} (same : A.card=B.card) (s : G)
    (V : Finset (Perm G)) (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,translateMatch A B (Equiv.mulRight s) g) :
    V.card≤A.card.factorial*((Fintype.card G)^(A.card-max (A∩U).card (B∩U).card)*
      (Fintype.card G-(U∪A∪B).card).factorial) := by
  classical
  let family (e : ↥A ≃ ↥B) := V.filter fun g => ∀ x : ↥A,g (e x).val=g x.val*s
  have cover : V⊆univ.biUnion family := by
    intro g hg
    obtain ⟨e,he⟩ := translate_match_iff_witness.mp (hit g hg)
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨hg,he⟩⟩
  have each (e : ↥A ≃ ↥B) := pinned_matching_bound e s (family e)
    (fun g hg h hh => agree g (mem_filter.mp hg).1 h (mem_filter.mp hh).1)
    (fun _ hg => (mem_filter.mp hg).2)
  let cap := A.card-max (A∩U).card (B∩U).card
  have dim (e : ↥A ≃ ↥B) : (freeHeads U e).card≤cap := by
    have := free_and_pinned_card (U:=U) e
    have := double_pin_bound (U:=U) e
    dsimp [cap]; omega
  let eqv : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using same)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (g:=fun _ => (Fintype.card G)^cap*(Fintype.card G-(U∪A∪B).card).factorial)
      (fun e _ => (each e).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos (dim e))))).trans_eq
      (by simp [Fintype.card_equiv eqv,cap]))

theorem scaled_fixed_shift_hits {U A B : Finset G} (disj : Disjoint A B) (same : A.card=B.card)
    {d : ℕ} (fits : d+(A.card-max (A∩U).card (B∩U).card)≤2*A.card-(A∩U).card-(B∩U).card)
    (room : 2*(U.card+2*A.card)≤Fintype.card G) (s : G) (g : Perm G) (V : Finset (Perm G))
    (fixed : V⊆pinnedFibre U g) (hit : ∀ h∈V,translateMatch A B (Equiv.mulRight s) h) :
    (Fintype.card G)^d*V.card≤(A.card.factorial*2^(2*A.card))*(pinnedFibre U g).card := by
  let v := Fintype.card G
  let q := 2*A.card-(A∩U).card-(B∩U).card
  let c := A.card-max (A∩U).card (B∩U).card
  have ha : (A∩U).card≤A.card := card_le_card inter_subset_left
  have hb : (B∩U).card≤B.card := card_le_card inter_subset_left
  have count := disjoint_pair_exposure U disj
  have total : (U∪A∪B).card=U.card+q := by dsimp [q]; omega
  have cap : q≤2*A.card := by dsimp [q]; omega
  have space : 2*(U.card+q)≤v := by dsimp [v]; omega
  have out := prescribed_completion_count same s V (fun h hh j hj x hx =>
    ((mem_filter.mp (fixed hh)).2 x hx).trans ((mem_filter.mp (fixed hj)).2 x hx).symm) hit
  rw [pinned_fibre_card]
  calc
    v^d*V.card ≤ v^d*(A.card.factorial*(v^c*(v-(U∪A∪B).card).factorial)) := Nat.mul_le_mul_left _ out
    _ = A.card.factorial*(v^(d+c)*(v-U.card-q).factorial) := by rw [total,Nat.sub_add_eq,pow_add]; ac_rfl
    _ ≤ A.card.factorial*(v^q*(v-U.card-q).factorial) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos fits))
    _ ≤ A.card.factorial*(2^q*(v-U.card).factorial) := Nat.mul_le_mul_left _ (pinned_completion_power space)
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cap))

#print axioms prescribed_completion_count
#print axioms scaled_fixed_shift_hits
end
end Erdos722.PrescribedInvolution
