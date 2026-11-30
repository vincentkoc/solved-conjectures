import Erdos722OddDisjointFailure
import Erdos722CriticalRegularPackingLimits

/-! Positive intersection ranks and self-matches give a uniform vanishing exceptional probability. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv Filter Topology CyclicPacking RegularPacking HigherRegularPacking RegularPoisson BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def oddResidualBound (v r k : ℕ) :=
  (∑ j∈(range r).erase 0,(v:ℝ)*pairEnvelope v r k j)+(v:ℝ)*selfEnvelope v r k

theorem odd_exceptional_fraction {r k : ℕ} (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (two : 2≤k) (rk : r≤k) (room : 2*k≤Fintype.card G) :
    ((oddExceptional D r k).card:ℝ)/(Fintype.card G).factorial≤oddResidualBound (Fintype.card G) r k := by
  let v := Fintype.card G
  let J := (range r).erase 0
  let off := fun g : G => J.biUnion (rankMatchLabels D (Equiv.mulRight g))
  let diag := fun g : G => D.biUnion (blockHit (fixedBlocks g k))
  let M := (univ : Finset G).erase 1
  let C := (∑ j∈J,pairEnvelope v r k j)+selfEnvelope v r k
  have cost (g : G) (mg : g∈M) : ((off g∪diag g).card:ℝ)≤v.factorial*C := by
    have ne := (mem_erase.mp mg).1
    have free (x : G) : x*g≠x := fun h => ne (mul_eq_left.mp h)
    have lower : ((off g).card:ℝ)≤∑ j∈J,(v.factorial:ℝ)*pairEnvelope v r k j := by
      apply (Nat.cast_le.mpr (card_biUnion_le : (off g).card≤_)).trans
      rw [Nat.cast_sum]
      exact sum_le_sum fun j hj => rank_match_envelope D _ free uniform thin two
        (mem_range.mp (mem_of_mem_erase hj)).le rk room
    rw [←mul_sum] at lower
    exact (show ((off g∪diag g).card:ℝ)≤(off g).card+(diag g).card by exact_mod_cast card_union_le ..).trans
      ((add_le_add lower (self_match_envelope D g ne uniform thin rk room)).trans_eq (mul_add ..).symm)
  have non : 0≤C := by dsimp [C,pairEnvelope,selfEnvelope];positivity
  have Fp : (0:ℝ)<v.factorial := by positivity
  have cap : (M.card:ℝ)≤v := by exact_mod_cast card_le_univ M
  apply (div_le_iff₀ Fp).mpr
  calc
    _≤M.card*((v.factorial:ℝ)*C) := real_biUnion_card M _ _ cost
    _≤(v:ℝ)*(v.factorial*C) := mul_le_mul_of_nonneg_right cap (mul_nonneg Fp.le non)
    _=_ := by simp only [C,J,oddResidualBound,←mul_sum];ring

theorem odd_residual_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => oddResidualBound v r (2*r+1)) atTop (𝓝 0) := by
  have pairs : Tendsto (fun v : ℕ => ∑ j∈(range r).erase 0,(v:ℝ)*pairEnvelope v r (2*r+1) j) atTop (𝓝 0) := by
    have sum := tendsto_finsetSum ((range r).erase 0) (fun j hj => positive_rank_cost_vanish
      (by omega : 2≤2*r+1) (Nat.pos_of_ne_zero (ne_of_mem_erase hj)) (mem_range.mp (mem_of_mem_erase hj)).le (by omega))
    simpa only [sum_const_zero] using sum
  simpa only [oddResidualBound,add_zero] using pairs.add (odd_self_cost_vanish rank (by omega : 2*r<2*r+1) (by omega))

#print axioms oddResidualBound
#print axioms odd_exceptional_fraction
#print axioms odd_residual_vanish
end
end Erdos722.OddRegularPoisson
