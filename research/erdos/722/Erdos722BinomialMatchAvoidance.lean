import Erdos722BinomialMatchBound
import Erdos722CyclicMatchAvoidance

/-! A finite collection of translate matches can be avoided using the
reciprocal binomial probability of each match. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical BigOperators
noncomputable section

def binomialMatchCost (N l : ℕ) : ℝ := 1/((N-l).choose l:ℝ)

theorem avoid_binomial_matches {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (A B : I → Finset X) (τ : I → Perm X)
    (rule : ∀ i,LongCycles (τ i) ((A i)∩(B i)).card ∨ ∀ g,¬translateMatch (A i) (B i) (τ i) g)
    (size : ∀ i,(A i).card=(B i).card) (room : ∀ i,2*(A i).card≤Fintype.card X)
    (budget : (∑ i,binomialMatchCost (Fintype.card X) (A i).card)<1) :
    ∃ g : Perm X,∀ i,¬translateMatch (A i) (B i) (τ i) g := by
  classical
  let N := Fintype.card X
  let H (i) := labelHits (A i) (B i) (τ i)
  have mass (i : I) : ((H i).card:ℝ)≤binomialMatchCost N (A i).card*N.factorial := by
    rcases rule i with long|impossible
    · have pair := room i
      have space : (A i).card≤N-(A i).card := by dsimp [N];omega
      have pos : (0:ℝ)<((N-(A i).card).choose (A i).card:ℝ) := by exact_mod_cast Nat.choose_pos space
      rw [binomialMatchCost,div_mul_eq_mul_div,one_mul,le_div_iff₀ pos]
      exact_mod_cast match_times_choose (A i) (B i) (τ i) long (size i)
    · have empty : H i=∅ := filter_eq_empty_iff.mpr (fun g _ => impossible g)
      rw [empty,card_empty,Nat.cast_zero,binomialMatchCost]
      positivity
  let bad := univ.biUnion H
  have lim : (bad.card:ℝ)≤(∑ i,binomialMatchCost N (A i).card)*N.factorial := by
    rw [sum_mul]
    exact (show (bad.card:ℝ)≤∑ i,((H i).card:ℝ) by
      exact_mod_cast (card_biUnion_le : bad.card≤∑ i,(H i).card)).trans (sum_le_sum fun i _ => mass i)
  have lt := lim.trans_lt (mul_lt_mul_of_pos_right budget (show (0:ℝ)<N.factorial by positivity))
  rw [one_mul] at lt
  have small : bad.card<(univ : Finset (Perm X)).card := by
    rw [card_univ,Fintype.card_perm]
    exact_mod_cast lt
  obtain ⟨g,_,clear⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨g,fun i yes => clear (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,yes⟩⟩)⟩

#print axioms binomialMatchCost
#print axioms avoid_binomial_matches
end
end Erdos722.CyclicPacking
