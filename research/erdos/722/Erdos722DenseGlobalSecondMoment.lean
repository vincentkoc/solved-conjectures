import Erdos722DenseConditionalSecondMoment

/-! An exact first moment and a finite second-moment bound for pairs of
disjoint blocks whose labelled images lie in a family of translated pairs. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
theorem first_moment_exact (k : ℕ) (P T : Finset (Finset G × Finset G))
    (src : P⊆ambientPairs G k) (dst : T⊆ambientPairs G k) :
    remainingOrbit (Fintype.card G) 0 k * (∑ g : Perm G, markedCount P T g) =
      P.card*T.card*(Fintype.card G).factorial := by
  let N := remainingOrbit (Fintype.card G) 0 k
  have each (s : Finset G × Finset G) (hs : s∈P) :
      N*(winnerFibre T s).card = T.card*(Fintype.card G).factorial := by
    simpa only [disjoint_pair_census, N, remainingOrbit, Nat.sub_zero, winnerFibre] using
      ambient_target_frequency (src hs) T dst
  rw [←winner_card_sum, mul_sum]
  exact (sum_congr rfl each).trans (by simp [Nat.mul_assoc])

theorem second_moment_bound {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P T : Finset (Finset G × Finset G)) (source : ∀ z∈P, z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P, Disjoint z.1 z.2)
    (target : ∀ t∈T, ∃ a : G, t.1.map (Equiv.mulRight a).toEmbedding=t.2) :
    let v := Fintype.card G
    let N := remainingOrbit v (2*k) k
    N*(∑ g : Perm G, (markedCount P T g)^2) ≤
      (N*contactAllowance v (2*k) r k+P.card*T.card)*(∑ g : Perm G, markedCount P T g) := by
  let v := Fintype.card G
  let N := remainingOrbit v (2*k) k
  let B := N*contactAllowance v (2*k) r k+P.card*T.card
  have row (s : Finset G × Finset G) (hs : s∈P) :
      N*(∑ g∈winnerFibre T s, markedCount P T g) ≤ B*(winnerFibre T s).card := by
    have size : (pairPoints s).card=2*k := by
      rw [pairPoints,card_union_of_disjoint (apart s hs),uniform _ (source s hs).1,
        uniform _ (source s hs).2,two_mul]
    have room : 2*((pairPoints s).card+2*k)≤v := by rw [size];omega
    have bound := conditional_count_total rank rk dense D uniform thin (pairPoints s) room P T
      source apart target (winnerFibre T s) (winner_fibre_stable T s)
    simpa only [size, N, v, B] using bound
  change N*(∑ g : Perm G, (markedCount P T g)^2) ≤ B*(∑ g : Perm G, markedCount P T g)
  rw [count_square_sum, ←winner_card_sum, mul_sum, mul_sum]
  exact sum_le_sum row

#print axioms first_moment_exact
#print axioms second_moment_bound
end
end Erdos722.DenseRegularCollisions
