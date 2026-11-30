import Erdos722DenseExposureDimension
import Erdos722MarkedPairIncidences

/-! Conditional first moment for pairs meeting an exposed set. At block size
`k ≤ 2*r` the touching pairs cost at most a constant times the group order
to the power `2*r-k`, one power below the total mean. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem matched_dimension_le {k a b : ℕ} (pos : 0<k) (ha : a≤k) (hb : b≤k) :
    matchingDimension k a b ≤ 2*k-a-b := by
  unfold matchingDimension
  split <;> omega

theorem touched_rank_hits {r k a b : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (g : Perm G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P, z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P, Disjoint z.1 z.2)
    (ranks : ∀ z∈P, (z.1∩U).card=a ∧ (z.2∩U).card=b) (touch : 0<a+b) :
    (∑ z∈P, (pinnedPairHits U g z).card) ≤
      (U.card.choose (min a r)*U.card.choose (min b r)) * (Fintype.card G)^(2*r-k) *
      ((k.factorial*2^(2*k))*(pinnedFibre U g).card) := by
  let v := Fintype.card G
  let e := (r-a)+(r-b)
  let slack := 2*r-k
  let d := e-slack
  let M := (k.factorial*2^(2*k))*(pinnedFibre U g).card
  let N := U.card.choose (min a r)*U.card.choose (min b r)
  have pos : 0<v := Fintype.card_pos
  have one (z : Finset G × Finset G) (hz : z∈P) :
      v^e*(pinnedPairHits U g z).card ≤ v^slack*M := by
    have sa := uniform _ (source z hz).1
    have sb := uniform _ (source z hz).2
    obtain ⟨aa,bb⟩ := ranks z hz
    have ha : a≤k := aa ▸ (card_le_card (s:=z.1∩U) inter_subset_left).trans_eq sa
    have hb : b≤k := bb ▸ (card_le_card (s:=z.2∩U) inter_subset_left).trans_eq sb
    have dim := contact_dimension rank dense ha hb touch
    have cap := matched_dimension_le (by omega : 0<k) ha hb
    have fit : d + matchingDimension k a b ≤ 2*k-a-b := by dsimp [d,e,slack]; omega
    have lim := scaled_conditional_translate_count (d:=d) (apart z hz) (sa.trans sb.symm)
      (by simpa only [sa, aa, bb] using fit) (by simpa only [sa] using room) g
      (pinnedPairHits U g z) (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    rw [sa] at lim
    calc
      _ ≤ v^(slack+d)*(pinnedPairHits U g z).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by dsimp [d]; omega))
      _ = v^slack*(v^d*(pinnedPairHits U g z).card) := by rw [pow_add, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ lim
  have census : P.card≤N*v^e := exposed_pair_count D uniform thin rk U a b P source ranks
  change (∑ z∈P, (pinnedPairHits U g z).card) ≤ N*v^slack*M
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n:=e))
  calc
    _ = ∑ z∈P, v^e*(pinnedPairHits U g z).card := mul_sum ..
    _ ≤ ∑ _z∈P, v^slack*M := sum_le_sum one
    _ = P.card*(v^slack*M) := by simp
    _ ≤ (N*v^e)*(v^slack*M) := Nat.mul_le_mul_right _ census
    _ = _ := by
      change (N*v^e)*(v^slack*M) = v^e*(N*v^slack*M)
      ring

#print axioms touched_rank_hits
end
end Erdos722.DenseRegularCollisions
