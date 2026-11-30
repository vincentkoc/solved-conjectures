import Erdos722PinnedSingleInvolution
import Erdos722FixedShiftFibreCaps

/-! At block size twice the rank, both kinds of contact save a factor
of the point count after paying for the choices of the source blocks. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem pair_exposure_scaled {U A B : Finset G} (apart : Disjoint A B) {r : ℕ} (rank : 0<r)
    (size : A.card=2*r) (same : A.card=B.card) {δ : ℕ}
    (gain : δ=0 ∨ (δ=1 ∧ 0<(A∩U).card+(B∩U).card ∧ min (A∩U).card (B∩U).card<2*r)) (room : 2*(U.card+2*A.card)≤Fintype.card G)
    (s : G) (g : Perm G) (V : Finset (Perm G)) (pin : V⊆pinnedFibre U g)
    (hit : ∀ h∈V,translateMatch A B (Equiv.mulRight s) h) :
    (Fintype.card G)^((r-(A∩U).card)+(r-(B∩U).card)+δ)*V.card ≤
      (A.card.factorial*2^(2*A.card))*(pinnedFibre U g).card := by
  apply scaled_fixed_shift_hits apart same _ room s g V pin hit
  have ha : (A∩U).card≤2*r := (card_le_card inter_subset_left).trans_eq size
  have hb : (B∩U).card≤2*r := (card_le_card inter_subset_left).trans_eq (same.symm.trans size)
  rw [size]
  rcases gain with eq | ⟨eq,touch,proper⟩
  · omega
  · have d := fixed_pair_contact_dimension rank touch proper
    omega

theorem single_exposure_scaled {U A : Finset G} {r : ℕ} (size : A.card=2*r)
    {δ : ℕ}
    (gain : δ=0 ∨ (δ=1 ∧ 0<(A∩U).card ∧ (A∩U).card<2*r))
    (room : 2*(U.card+2*r)≤Fintype.card G) {s : G} (order : orderOf s=2)
    (g : Perm G) (V : Finset (Perm G)) (pin : V⊆pinnedFibre U g)
    (hit : ∀ h∈V,A.map h.toEmbedding∈fixedBlocks s (2*r)) :
    (Fintype.card G)^((r-(A∩U).card)+δ)*V.card ≤
      (A.card.factorial*2^(2*r))*(pinnedFibre U g).card := by
  let v := Fintype.card G
  let q := 2*r-(A∩U).card
  let d := r-(A∩U).card+δ
  have fits : d+q/2≤q := by
    dsimp [d,q]
    rcases gain with eq | ⟨eq,touch,proper⟩
    · omega
    · have := fixed_single_contact_dimension touch proper
      omega
  have small : q≤2*r := Nat.sub_le ..
  have pinned : (A∩U).card≤2*r := (card_le_card inter_subset_left).trans_eq size
  have both := card_union_add_card_inter A U
  have total : (U∪A).card=U.card+q := by rw [union_comm]; dsimp [q]; omega
  have rc : 2*(U.card+q)≤v := by dsimp [v]; omega
  have out := conditional_singleton_count size order g V pin hit
  rw [pinned_fibre_card]
  calc
    v^d*V.card ≤ v^d*(v^(q/2)*(A.card.factorial*(v-(U∪A).card).factorial)) := Nat.mul_le_mul_left _ out
    _ = A.card.factorial*(v^(d+q/2)*(v-U.card-q).factorial) := by rw [total,Nat.sub_add_eq,pow_add v d (q/2)]; ac_rfl
    _ ≤ A.card.factorial*(v^q*(v-U.card-q).factorial) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos fits))
    _ ≤ A.card.factorial*(2^q*(v-U.card).factorial) := Nat.mul_le_mul_left _ (pinned_completion_power rc)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))

#print axioms pair_exposure_scaled
#print axioms single_exposure_scaled
end
end Erdos722.PrescribedInvolution
