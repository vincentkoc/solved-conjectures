import Erdos722RegularBlockCosets
import Erdos722BinomialMatchBound
import Erdos722TwoBlockHitBound

/-! Rates for fixed and distinct block matches when a regular action is relabelled. -/
namespace Erdos722.RegularPacking
open Finset Equiv CyclicPacking BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem self_label_rate (g : G) {A : Finset G} {k : ℕ} (size : A.card=k) :
    ((blockHit (fixedBlocks g k) A).card:ℝ) =
      ((fixedBlocks g k).card:ℝ)/((Fintype.card G).choose k:ℝ)*(Fintype.card G).factorial := by
  have eq := blockHit_count (fixedBlocks g k)
    (fun C hc => (mem_powersetCard.mp (mem_filter.mp hc).1).2) size
  rw [Fintype.card_perm] at eq
  have pos : 0<(((Fintype.card G).choose k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_pos (size ▸ card_le_univ A)
  rw [div_mul_eq_mul_div,eq_div_iff pos.ne']
  exact_mod_cast (by rw [mul_comm,eq,mul_comm] :
    (blockHit (fixedBlocks g k) A).card*(Fintype.card G).choose k=
      (fixedBlocks g k).card*(Fintype.card G).factorial)

theorem distinct_label_rate {g : G} (other : g≠1) {A B : Finset G} {k : ℕ}
    (sizeA : A.card=k) (sizeB : B.card=k) (meet : (A∩B).card≤1) (room : 2*k≤Fintype.card G) :
    ((labelHits A B (Equiv.mulRight g)).card:ℝ) ≤
      1/((Fintype.card G-k).choose k:ℝ)*(Fintype.card G).factorial := by
  have long : LongCycles (Equiv.mulRight g) (A∩B).card := by
    intro C pos small eq
    have dvd := order_dvd_of_fixed_block eq
    have pc := card_pos.mpr pos
    rw [show C.card=1 by omega] at dvd
    exact other (orderOf_eq_one_iff.mp (Nat.dvd_one.mp dvd))
  have bound := match_times_choose A B (Equiv.mulRight g) long (sizeA.trans sizeB.symm)
  rw [sizeA] at bound
  have pos : 0<(((Fintype.card G-k).choose k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k≤Fintype.card G-k)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pos]
  exact_mod_cast bound

theorem real_biUnion_card {I X : Type*} [DecidableEq X] (S : Finset I) (F : I → Finset X)
    (c : ℝ) (bound : ∀ i∈S,((F i).card:ℝ)≤c) : ((S.biUnion F).card:ℝ) ≤ S.card*c := by
  calc
    _ ≤ ∑ i∈S,((F i).card:ℝ) := by exact_mod_cast (card_biUnion_le : (S.biUnion F).card≤∑ i∈S,(F i).card)
    _ ≤ ∑ _i∈S,c := sum_le_sum bound
    _ = _ := by simp

#print axioms self_label_rate
#print axioms distinct_label_rate
#print axioms real_biUnion_card
end
end Erdos722.RegularPacking
