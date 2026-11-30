import Erdos722PrescribedInvolutionContacts
import Erdos722ExposedPartialBlockPairs

/-! An incidence estimate on one fibre of the exposed point labels. The loss
of source choices in each intersection class cancels its conditional exponent. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv CyclicPacking OddRegularPoisson RegularPacking
open scoped Classical
noncomputable section

theorem exposed_incidence_sum {I J : Type*} [DecidableEq J] (P : Finset I) (K : Finset J)
    (key : I → J) (deg : J → ℕ) (hits : I → ℕ) {v B M δ : ℕ} (vp : 0<v)
    (maps : ∀ i∈P,key i∈K) (census : ∀ j∈K,(P.filter fun i => key i=j).card≤B*v^(deg j))
    (one : ∀ i∈P,v^(deg (key i)+δ)*hits i≤M) :
    v^δ*(∑ i∈P,hits i)≤K.card*B*M := by
  have row (j : J) (hj : j∈K) : v^δ*(∑ i∈P.filter (fun i => key i=j),hits i)≤B*M := by
    let F := P.filter (fun i => key i=j)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos vp (n:=deg j))
    calc
      _ = ∑ i∈F,v^(deg j+δ)*hits i := by rw [←mul_sum,pow_add,Nat.mul_assoc]
      _ ≤ ∑ _i∈F,M := sum_le_sum fun i hi => by
        have h := one i (mem_filter.mp hi).1
        simpa only [(mem_filter.mp hi).2] using h
      _ = F.card*M := by simp
      _ ≤ (B*v^(deg j))*M := Nat.mul_le_mul_right _ (census j hj)
      _ = _ := by ac_rfl
  calc
    _ = ∑ j∈K,v^δ*(∑ i∈P.filter (fun i => key i=j),hits i) := by rw [←mul_sum,sum_fiberwise_of_maps_to maps]
    _ ≤ ∑ _j∈K,B*M := sum_le_sum row
    _ = _ := by simp [Nat.mul_assoc]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem pinned_single_contacts {r δ : ℕ} (D P : Finset (Finset G)) (sub : P⊆D)
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (U : Finset G) (room : 2*(U.card+2*r)≤Fintype.card G) (g : Perm G)
    {s : G} (order : orderOf s=2) (proper : ∀ A∈P,δ=0 ∨ (δ=1 ∧ 0<(A∩U).card ∧ (A∩U).card<2*r)) :
    (Fintype.card G)^δ*(∑ A∈P,((pinnedFibre U g).filter fun h => A.map h.toEmbedding∈fixedBlocks s (2*r)).card)≤
      ((2*r+1)*2^U.card)*(((2*r).factorial*2^(2*r))*(pinnedFibre U g).card) := by
  let K := range (2*r+1)
  let key := fun A : Finset G => (A∩U).card
  have census (j : ℕ) (_ : j∈K) : (P.filter fun A => key A=j).card≤2^U.card*(Fintype.card G)^(r-j) := by
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact (exposed_block_count D uniform thin (by omega) U j).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..))
  simpa only [K,card_range] using exposed_incidence_sum P K key (fun j => r-j)
    (fun A => ((pinnedFibre U g).filter fun h => A.map h.toEmbedding∈fixedBlocks s (2*r)).card)
    Fintype.card_pos (fun A ha => mem_range.mpr (Nat.lt_succ_of_le (by
      exact (card_le_card inter_subset_left).trans_eq (uniform A (sub ha))))) census
    (fun A ha => by
      have lim := single_exposure_scaled (uniform A (sub ha)) (proper A ha) room order
        g ((pinnedFibre U g).filter fun h => A.map h.toEmbedding∈fixedBlocks s (2*r))
        (filter_subset ..) (fun _ hh => (mem_filter.mp hh).2)
      rwa [uniform A (sub ha)] at lim)

theorem pinned_pair_contacts {r δ : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (U : Finset G) (room : 2*(U.card+2*(2*r))≤Fintype.card G) (g : Perm G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) (s : G)
    (touch : ∀ z∈P,δ=0 ∨ (δ=1 ∧ 0<(z.1∩U).card+(z.2∩U).card ∧ min (z.1∩U).card (z.2∩U).card<2*r)) :
    (Fintype.card G)^δ*(∑ z∈P,((pinnedFibre U g).filter fun h => translateMatch z.1 z.2 (Equiv.mulRight s) h).card)≤
      ((2*r+1)^2*(2^U.card)^2)*(((2*r).factorial*2^(2*(2*r)))*(pinnedFibre U g).card) := by
  let k := 2*r
  let K := range (k+1) ×ˢ range (k+1)
  let key := fun z : Finset G × Finset G => ((z.1∩U).card,(z.2∩U).card)
  have maps : ∀ z∈P,key z∈K := fun z hz => mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).1))),
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (uniform _ (source z hz).2)))⟩
  have census (j : ℕ×ℕ) (_ : j∈K) :
      (P.filter fun z => key z=j).card≤(2^U.card)^2*(Fintype.card G)^((r-j.1)+(r-j.2)) := by
    have h := exposed_pair_count D uniform thin (by omega) U j.1 j.2 _
      (fun z hz => source z (mem_filter.mp hz).1)
      (fun z hz => Prod.mk.inj (show key z=j from (mem_filter.mp hz).2))
    exact h.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.choose_le_two_pow ..)
      (Nat.choose_le_two_pow ..)).trans_eq (pow_two _).symm))
  simpa only [K,k,card_product,card_range,←pow_two] using exposed_incidence_sum P K key
    (fun j => (r-j.1)+(r-j.2)) (fun z => ((pinnedFibre U g).filter fun h =>
      translateMatch z.1 z.2 (Equiv.mulRight s) h).card) Fintype.card_pos maps census
    (fun z hz => by
      have sz := uniform z.1 (source z hz).1
      have same := sz.trans (uniform z.2 (source z hz).2).symm
      have lim := pair_exposure_scaled (apart z hz) rank sz same (touch z hz)
        (by simpa only [sz] using room) s g ((pinnedFibre U g).filter fun h =>
          translateMatch z.1 z.2 (Equiv.mulRight s) h) (filter_subset ..) (fun _ hh => (mem_filter.mp hh).2)
      rwa [sz] at lim)

#print axioms exposed_incidence_sum
#print axioms pinned_single_contacts
#print axioms pinned_pair_contacts
end
end Erdos722.PrescribedInvolution
