import Erdos722MarkedPoissonComparison
import Erdos722ConditionalMarkedWinners
import Erdos722RegularPairTargets

/-! Disintegrate the first and second moments over the event that one
particular ordered pair hits the target family. Only its point images matter. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def winnerFibre (T : Finset (Finset X × Finset X)) (s : Finset X × Finset X) :=
  univ.filter fun g : Perm X => pairRelabel g s∈T

theorem winner_fibre_stable (T : Finset (Finset X × Finset X)) (s : Finset X × Finset X)
    (g : Perm X) (win : g∈winnerFibre T s) (h : Perm X) (hh : h∈pinnedFibre (pairPoints s) g) :
    h∈winnerFibre T s := by
  have same (S : Finset X) (sub : S⊆pairPoints s) : S.map h.toEmbedding = S.map g.toEmbedding := by
    rw [map_eq_image, map_eq_image]
    exact image_congr (fun x hx => (mem_filter.mp hh).2 x (sub hx))
  have eq : pairRelabel h s = pairRelabel g s :=
    Prod.ext (same s.1 subset_union_left) (same s.2 subset_union_right)
  exact mem_filter.mpr ⟨mem_univ _, eq ▸ (mem_filter.mp win).2⟩

theorem weighted_winner_count (P T : Finset (Finset X × Finset X)) (f : Perm X → ℕ) :
    (∑ g : Perm X, markedCount P T g*f g) = ∑ s∈P, ∑ g∈winnerFibre T s, f g := by
  classical
  simp only [markedCount, markedWinners, card_filter, sum_mul, ite_mul, one_mul, zero_mul,
    winnerFibre, sum_filter]
  exact sum_comm

theorem winner_card_sum (P T : Finset (Finset X × Finset X)) :
    (∑ s∈P, (winnerFibre T s).card) = ∑ g : Perm X, markedCount P T g := by
  simpa using (weighted_winner_count P T (fun _ => 1)).symm

theorem count_square_sum (P T : Finset (Finset X × Finset X)) :
    (∑ g : Perm X, (markedCount P T g)^2) =
      ∑ s∈P, ∑ g∈winnerFibre T s, markedCount P T g := by
  simpa only [pow_two] using weighted_winner_count P T (markedCount P T)

#print axioms winnerFibre
#print axioms winner_fibre_stable
#print axioms weighted_winner_count
#print axioms winner_card_sum
#print axioms count_square_sum
end
end Erdos722.DenseRegularCollisions
