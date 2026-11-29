import Erdos478HalfWindowScale
import Erdos478RobustHalfWitness

/-! Count primes with half-interval deficits at the same scale as the deletion diameter. -/
namespace Erdos478.RobustHalves
open Finset EffectiveResolvent
open scoped Classical

theorem many_half_witnesses {n d X : ℕ} (dp : 0 < d) (large : 8*d ≤ n)
    (count : tower (n*(n+1)/d) < ((range (X+1)).filter (CompleteEvenWitness n)).card) :
    let H := tower (n*(n+1)/(8*d))
    H < ((range (X+1)).filter (HalfWitness n H)).card := by
  let Q := n*(n+1)
  let b := Q/(8*d)
  let q := Q/d
  have np : 0 < n := by omega
  have nb : n ≤ b := (Nat.le_div_iff_mul_le (by positivity : 0 < 8*d)).mpr
    (Nat.mul_le_mul_left n (by omega : 8*d ≤ n+1))
  have bb : 4 ≤ b := by omega
  have qb : 8*b ≤ q := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm,b] using Nat.div_mul_le_self Q (8*d)
  let H := tower b
  let U := tower (4*b)
  let A := (range (X+1)).filter (CompleteEvenWitness n)
  let G := (range (X+1)).filter (HalfWitness n H)
  have cover : A ⊆ range (U+1) ∪ G := by
    intro p hp
    obtain ⟨atX,wit⟩ := mem_filter.mp hp
    by_cases small : p ≤ U
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨atX,complete_to_halves np wit
        ((tower_size_bound nb bb).trans_lt (by omega : U < p))⟩)
  have card := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at card
  have room := count_room bb qb
  change tower q < A.card at count
  change U + 1 + H ≤ tower q at room
  change H < G.card
  omega

#print axioms many_half_witnesses
end Erdos478.RobustHalves
