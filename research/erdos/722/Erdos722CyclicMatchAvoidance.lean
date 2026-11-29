import Erdos722CyclicMatchPower

/-! One free-point labelling can avoid a finite list of matches for a
prescribed set of permutations. The same labelling serves every permutation. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical BigOperators
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def matchCost (N k l : ℕ) : ℝ := (k.factorial*2^(2*k):ℕ)/(N:ℝ)^l

theorem avoid_matches {I : Type*} [Fintype I] (A B : I → Finset X) (τ : I → Perm X)
    (k : ℕ) (rule : ∀ i,LongCycles (τ i) ((A i)∩(B i)).card ∨ ∀ g,¬translateMatch (A i) (B i) (τ i) g) (size : ∀ i,(A i).card=(B i).card)
    (cap : ∀ i,(A i).card≤k) (room : 4*k≤Fintype.card X) (positive : 0<Fintype.card X)
    (budget : (∑ i,matchCost (Fintype.card X) k (A i).card)<1) :
    ∃ g : Perm X,∀ i,¬translateMatch (A i) (B i) (τ i) g := by
  classical
  let N := Fintype.card X
  let H (i) := labelHits (A i) (B i) (τ i)
  have cost (i : I) : ((H i).card:ℝ)≤matchCost N k (A i).card*N.factorial := by
    rcases rule i with long|impossible
    · have scale := scaled_match_bound (A i) (B i) (τ i) long (size i) (cap i) room
      unfold matchCost
      rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (Nat.cast_pos.mpr positive) _)]
      exact_mod_cast scale
    · have empty : H i=∅ := filter_eq_empty_iff.mpr (fun g _ => impossible g)
      rw [empty,card_empty,Nat.cast_zero]
      unfold matchCost
      positivity
  let bad := univ.biUnion H
  have sum : (bad.card:ℝ)≤(∑ i,matchCost N k (A i).card)*N.factorial := by
    rw [sum_mul]
    exact (show (bad.card:ℝ)≤∑ i,((H i).card:ℝ) by
      exact_mod_cast (card_biUnion_le : bad.card≤∑ i,(H i).card)).trans (sum_le_sum fun i _ => cost i)
  have lt := sum.trans_lt (mul_lt_mul_of_pos_right budget (show (0:ℝ)<N.factorial by positivity))
  rw [one_mul] at lt
  have small : bad.card<(univ : Finset (Perm X)).card := by
    rw [card_univ,Fintype.card_perm]
    exact_mod_cast lt
  obtain ⟨g,_,clear⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨g,fun i yes => clear (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,yes⟩⟩)⟩

theorem sum_within_rows {T L : Type*} [Fintype T] [Fintype L] (P : L → Type*) [∀ l,Fintype (P l)]
    (c : L → ℝ) :
    (∑ i : T × ((l : L) × (P l × P l)),c i.2.1) =
      Fintype.card T * ∑ l,(Fintype.card (P l):ℝ)^2*c l := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,pow_two]

#print axioms avoid_matches
#print axioms sum_within_rows
end
end Erdos722.CyclicPacking
