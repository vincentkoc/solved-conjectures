import Erdos722ConditionalPairCapacity
import Erdos722ExposedPartialBlockPairs

/-! Conditional sums of regular translation events in a partial Steiner packing at odd block size. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def pinnedPairHits (U : Finset G) (g : Perm G) (z : Finset G × Finset G) : Finset (Perm G) :=
  (pinnedFibre U g).filter fun h => ∃ a : G,translateMatch z.1 z.2 (Equiv.mulRight a) h

def exposureSaving (k a b : ℕ) : ℕ := if 0<a+b ∧ (a<k ∨ b<k) then 1 else 0

theorem conditional_rank_incidence {r k a b δ : ℕ} (hr : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (g : Perm G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2)
    (ranks : ∀ z∈P,(z.1∩U).card=a ∧ (z.2∩U).card=b) (gain : δ≤exposureSaving k a b) :
    (Fintype.card G)^δ*(∑ z∈P,(pinnedPairHits U g z).card)≤
      (U.card.choose (min a r)*U.card.choose (min b r))*
      ((k.factorial*2^(2*k))*(pinnedFibre U g).card) := by
  let v := Fintype.card G
  let e := (r-a)+(r-b)
  let M := (k.factorial*2^(2*k))*(pinnedFibre U g).card
  let N := U.card.choose (min a r)*U.card.choose (min b r)
  have pos : 0<v := Fintype.card_pos
  have one (z : Finset G × Finset G) (h : z∈P) : v^(e+δ)*(pinnedPairHits U g z).card≤M := by
    have sa := uniform z.1 (source z h).1
    have sb := uniform z.2 (source z h).2
    have count := odd_conditional_translate_count hr (apart z h) (sa.trans size) (sa.trans sb.symm)
      (by simpa only [sa] using room) g (pinnedPairHits U g z) (filter_subset ..)
      (fun _ h => (mem_filter.mp h).2)
    rw [(ranks z h).1,(ranks z h).2,sa,sb] at count
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.add_le_add_left gain e))).trans count
  have census : P.card≤N*v^e := exposed_pair_count D uniform thin (by omega) U a b P source ranks
  change v^δ*(∑ z∈P,(pinnedPairHits U g z).card)≤N*M
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n:=e))
  calc
    _ = ∑ z∈P,v^(e+δ)*(pinnedPairHits U g z).card := by rw [←mul_sum,pow_add v e δ,Nat.mul_assoc]
    _ ≤ ∑ _z∈P,M := sum_le_sum one
    _ = P.card*M := by simp
    _ ≤ (N*v^e)*M := Nat.mul_le_mul_right _ census
    _ = _ := by ac_rfl

/-- A uniform bound over every marked source pair; touched, non-contained pairs may take δ=1. -/
theorem conditional_pair_incidence {r k δ : ℕ} (hr : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (g : Perm G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2)
    (gain : ∀ z∈P,δ≤exposureSaving k (z.1∩U).card (z.2∩U).card) :
    (Fintype.card G)^δ*(∑ z∈P,(pinnedPairHits U g z).card)≤
      ((k+1)^2*(2^U.card)^2)*((k.factorial*2^(2*k))*(pinnedFibre U g).card) := by
  let key (z : Finset G × Finset G) := ((z.1∩U).card,(z.2∩U).card)
  let K := range (k+1) ×ˢ range (k+1)
  let hits (z : Finset G × Finset G) := (pinnedPairHits U g z).card
  let v := Fintype.card G
  let M := (k.factorial*2^(2*k))*(pinnedFibre U g).card
  have maps : ∀ z∈P,key z∈K := by
    intro z hz
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).1)))
    · exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).2)))
  have row (j : ℕ × ℕ) : v^δ*(∑ z∈P.filter (fun z => key z=j),hits z)≤(2^U.card)^2*M := by
    let F := P.filter (fun z => key z=j)
    by_cases non : F.Nonempty
    · obtain ⟨w,hw⟩ := non
      have ranks : ∀ z∈F,(z.1∩U).card=j.1 ∧ (z.2∩U).card=j.2 := by
        intro z hz
        exact Prod.mk.inj (mem_filter.mp hz).2
      have win := gain w (mem_filter.mp hw).1
      rw [(ranks w hw).1,(ranks w hw).2] at win
      have lim := conditional_rank_incidence hr size D uniform thin U room g F
        (fun z h => source z (mem_filter.mp h).1) (fun z h => apart z (mem_filter.mp h).1) ranks win
      exact lim.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.choose_le_two_pow ..)
        (Nat.choose_le_two_pow ..)).trans_eq (pow_two ..).symm))
    · have zero : F=∅ := not_nonempty_iff_eq_empty.mp non
      change v^δ*(∑ z∈F,hits z)≤_
      simp [zero]
  calc
    _ = ∑ j∈K,v^δ*(∑ z∈P.filter (fun z => key z=j),hits z) := by rw [←mul_sum,sum_fiberwise_of_maps_to maps]
    _ ≤ ∑ _j∈K,(2^U.card)^2*M := sum_le_sum fun j _ => row j
    _ = _ := by simp [K,pow_two,M];ring

#print axioms pinnedPairHits
#print axioms exposureSaving
#print axioms conditional_rank_incidence
#print axioms conditional_pair_incidence
end
end Erdos722.OddRegularPoisson
