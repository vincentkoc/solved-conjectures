import Erdos722DenseConditionalContacts
import Erdos722ConditionalMarkedWinners

/-! Sum the contact bound over the two intersection sizes and over all
pointwise fibres in an event determined by the exposed points. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv CyclicPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem pinned_contact_count {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (g : Perm G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P, z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P, Disjoint z.1 z.2)
    (touch : ∀ z∈P, 0<(z.1∩U).card+(z.2∩U).card) :
    (∑ z∈P, (pinnedPairHits U g z).card) ≤
      ((k+1)^2*(2^U.card)^2)*(Fintype.card G)^(2*r-k)*
        ((k.factorial*2^(2*k))*(pinnedFibre U g).card) := by
  let key (z : Finset G × Finset G) := ((z.1∩U).card, (z.2∩U).card)
  let K := range (k+1) ×ˢ range (k+1)
  let hits (z : Finset G × Finset G) := (pinnedPairHits U g z).card
  let M := (Fintype.card G)^(2*r-k)*((k.factorial*2^(2*k))*(pinnedFibre U g).card)
  have maps : ∀ z∈P, key z∈K := by
    intro z hz
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).1))),
        mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).2)))⟩
  have row (j : ℕ × ℕ) : (∑ z∈P.filter (fun z => key z=j), hits z) ≤ (2^U.card)^2*M := by
    let F := P.filter (fun z => key z=j)
    by_cases non : F.Nonempty
    · obtain ⟨w,hw⟩ := non
      have ranks : ∀ z∈F, (z.1∩U).card=j.1 ∧ (z.2∩U).card=j.2 := fun z hz =>
        Prod.mk.inj (mem_filter.mp hz).2
      have contact := touch w (mem_filter.mp hw).1
      rw [(ranks w hw).1, (ranks w hw).2] at contact
      have lim := touched_rank_hits rank rk dense D uniform thin U room g F
        (fun z hz => source z (mem_filter.mp hz).1) (fun z hz => apart z (mem_filter.mp hz).1) ranks contact
      rw [Nat.mul_assoc] at lim
      exact lim.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.choose_le_two_pow ..)
        (Nat.choose_le_two_pow ..)).trans_eq (pow_two ..).symm))
    · have empty : F=∅ := not_nonempty_iff_eq_empty.mp non
      change (∑ z∈F, hits z)≤_
      simp [empty]
  calc
    _ = ∑ j∈K, ∑ z∈P.filter (fun z => key z=j), hits z := (sum_fiberwise_of_maps_to maps hits).symm
    _ ≤ ∑ _j∈K, (2^U.card)^2*M := sum_le_sum fun j _ => row j
    _ = _ := by simp [K,M,pow_two]; ring

theorem conditional_contact_winners {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (P T : Finset (Finset G × Finset G))
    (source : ∀ z∈P, z.1∈D ∧ z.2∈D) (apart : ∀ z∈P, Disjoint z.1 z.2)
    (touch : ∀ z∈P, 0<(z.1∩U).card+(z.2∩U).card)
    (target : ∀ t∈T, ∃ a : G, t.1.map (Equiv.mulRight a).toEmbedding=t.2)
    (V : Finset (Perm G)) (stable : ∀ g∈V, ∀ h∈pinnedFibre U g, h∈V) :
    (∑ h∈V, (markedWinners P T h).card) ≤
      (((k+1)^2*(2^U.card)^2)*(Fintype.card G)^(2*r-k)*(k.factorial*2^(2*k)))*V.card := by
  have bound (g : Perm G) (_ : g∈V) :
      1*(∑ h∈pinnedFibre U g, (markedWinners P T h).card) ≤
      (((k+1)^2*(2^U.card)^2)*(Fintype.card G)^(2*r-k)*(k.factorial*2^(2*k)))*(pinnedFibre U g).card := by
    rw [one_mul]
    exact (pinned_winner_sum U g P T target).trans
      ((pinned_contact_count rank rk dense D uniform thin U room g P source apart touch).trans_eq
        (Nat.mul_assoc ..).symm)
  simpa only [one_mul] using sum_over_pinned_fibres U V (fun h => (markedWinners P T h).card) 1 _ stable bound

#print axioms pinned_contact_count
#print axioms conditional_contact_winners
end
end Erdos722.DenseRegularCollisions
