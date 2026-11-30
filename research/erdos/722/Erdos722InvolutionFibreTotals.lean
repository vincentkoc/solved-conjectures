import Erdos722InvolutionMarkedFamilies
import Erdos722PinnedInvolutionIncidences
import Erdos722ConditionalMarkedWinners

/-! A stable event is a union of pointwise fibres. Count both kinds of winner
inside it, with a factor of the order saved when each contact is proper. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def localBudget (u k : ℕ) := (k+1)*2^u*(k.factorial*2^k)+
  (k+1)^2*(2^u)^2*(k.factorial*2^(2*k))

theorem local_budget_mono {u m : ℕ} (h : u≤m) (k : ℕ) : localBudget u k≤localBudget m k := by
  unfold localBudget
  gcongr <;> decide

theorem stable_mixed_winners {r δ : ℕ} (rank : 0<r) (D P : Finset (Finset G)) (sub : P⊆D)
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (U : Finset G) (room : 2*(U.card+2*(2*r))≤Fintype.card G)
    (Q : Finset (Finset G×Finset G)) (ss : Q⊆orientedSources D) {s : G} (ord : orderOf s=2)
    (one : ∀ A∈P,δ=0 ∨ (δ=1 ∧ 0<(A∩U).card ∧ (A∩U).card<2*r))
    (two : ∀ z∈Q,δ=0 ∨ (δ=1 ∧ 0<(z.1∩U).card+(z.2∩U).card ∧ min (z.1∩U).card (z.2∩U).card<2*r))
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre U g,h∈V) :
    (Fintype.card G)^δ*(∑ h∈V,markedCount (markBlocks P∪Q) (mixedTargets s (2*r)) h)≤
      localBudget U.card (2*r)*V.card := by
  apply sum_over_pinned_fibres U V _ _ _ stable
  intro g _
  let H := pinnedFibre U g
  let k := 2*r
  have e1 : ∑ h∈H,(P.filter fun A => A.map h.toEmbedding∈fixedBlocks s k).card =
      ∑ A∈P,(H.filter fun h => A.map h.toEmbedding∈fixedBlocks s k).card := by
    simp only [card_filter]
    exact sum_comm
  have e2 : ∑ h∈H,markedCount Q (shiftTargets s k) h ≤
      ∑ z∈Q,(H.filter fun h => translateMatch z.1 z.2 (Equiv.mulRight s) h).card := by
    simp only [markedCount,markedWinners,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro h _
    split_ifs with hit matched matched
    · exact le_rfl
    · exact False.elim (matched (mem_shift_targets.mp hit).2.2.symm)
    · exact Nat.zero_le _
    · exact le_rfl
  have b1 := pinned_single_contacts D P sub uniform thin U (by omega) g ord one
  have b2 := pinned_pair_contacts rank D uniform thin U room g Q (fun z hz => (oriented_source_data D (ss hz)).1)
    (fun z hz => (oriented_source_data D (ss hz)).2.1) s two
  simp_rw [mixed_winner_count (by omega : 0<2*r) uniform ss]
  rw [sum_add_distrib,Nat.mul_add]
  change _≤localBudget U.card k*H.card
  rw [localBudget,Nat.add_mul]
  apply Nat.add_le_add
  · rw [show (∑ h∈pinnedFibre U g,(P.filter fun A => A.map h.toEmbedding∈fixedBlocks s (2*r)).card)=_ from e1]
    exact b1.trans_eq (Nat.mul_assoc ..).symm
  · exact ((Nat.mul_le_mul_left _ e2).trans b2).trans_eq (Nat.mul_assoc ..).symm

#print axioms localBudget
#print axioms local_budget_mono
#print axioms stable_mixed_winners
end
end Erdos722.PrescribedInvolution
