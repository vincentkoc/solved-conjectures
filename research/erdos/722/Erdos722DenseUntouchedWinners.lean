import Erdos722DenseOutsidePairImages
import Erdos722DenseAmbientPairCensus

/-! For source pairs avoiding the exposed points, the conditional expected
number of winners has the exact remaining orbit size in its denominator. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem untouched_winner_count (U : Finset X) {k : ℕ} (P T : Finset (Finset X × Finset X))
    (src : P⊆ambientPairs X k) (away : ∀ z∈P, z.1⊆Uᶜ ∧ z.2⊆Uᶜ)
    (V : Finset (Perm X)) (stable : ∀ g∈V, ∀ h∈pinnedFibre U g, h∈V) :
    ((Fintype.card X-U.card).choose k * (Fintype.card X-U.card-k).choose k) *
        (∑ h∈V, (markedWinners P T h).card) ≤ P.card*T.card*V.card := by
  let N := (Fintype.card X-U.card).choose k * (Fintype.card X-U.card-k).choose k
  apply sum_over_pinned_fibres U V (fun h => (markedWinners P T h).card) N _ stable
  intro g _
  let F := pinnedFibre U g
  have expand : (∑ h∈F, (markedWinners P T h).card) =
      ∑ z∈P, (F.filter fun h => pairRelabel h z∈T).card := by
    simp only [markedWinners, card_filter]
    exact sum_comm
  have one (z : Finset X × Finset X) (hz : z∈P) :
      N * (F.filter fun h => pairRelabel h z∈T).card ≤ T.card*F.card := by
    have lim := outside_pair_frequency g (src hz) (away z hz).1 (away z hz).2 T
    simpa only [disjoint_pair_census, Fintype.card_coe, card_compl, N, F] using lim
  change N*(∑ h∈F, (markedWinners P T h).card) ≤ P.card*T.card*F.card
  rw [expand,mul_sum]
  exact (sum_le_sum one).trans_eq (by simp [Nat.mul_assoc])

#print axioms untouched_winner_count
end
end Erdos722.DenseRegularCollisions
