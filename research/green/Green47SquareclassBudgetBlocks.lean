import Green47SquareclassSimplexBlocks
import Green47CompletionDiscriminants

/-! Simplex blocks give finite nonsquare sets of size twice their maximum
local negative count minus one at every power-of-two budget. -/

namespace Green47SquareclassBudgetBlocks

open Finset Green47CompletionDiscriminants Green47SquareclassSimplexBlocks

def feasible (w n : ℕ) : Prop := ∃ E : Finset ℕ, E.card=n ∧
  (∀ e∈E, ¬IsSquare e) ∧ ∀ p : ℕ, p.Prime → (negative E p).card ≤ w

theorem count_le_half (F : Finset ℕ) {p : ℕ} [Fact p.Prime]
    (sumNonneg : 0 ≤ ∑ x ∈ F, legendreSym p x) : 2*(negative F p).card ≤ F.card := by
  classical
  have each (x : ℕ) (_ : x∈F) :
      (2:ℤ)*(if ¬IsSquare (x:ZMod p) then 1 else 0) ≤ 1-legendreSym p x := by
    by_cases ns : ¬IsSquare (x:ZMod p)
    · rw [if_pos ns,(legendreSym.eq_neg_one_iff' p).mpr ns]; decide
    rw [if_neg ns]
    by_cases hz : ((x:ℤ):ZMod p)=0
    · rw [(legendreSym.eq_zero_iff p x).mpr hz]; decide
    · rcases legendreSym.eq_one_or_neg_one p hz with z|z <;> omega
  have estimate := sum_le_sum (s := F) each
  rw [←mul_sum,sum_sub_distrib] at estimate
  have mass : (∑ x ∈ F, if ¬IsSquare (x:ZMod p) then (1:ℤ) else 0)=(negative F p).card := by
    rw [Finset.sum_boole]
    congr 2
    ext x; simp [mem_negative]
  rw [mass] at estimate
  simp only [sum_const,nsmul_eq_mul,mul_one] at estimate
  omega

theorem power_block (j : ℕ) : feasible (2^j) (2*2^j-1) := by
  classical
  obtain ⟨F,one,size,_,sq,chars⟩ := block (j+1)
  refine ⟨F.erase 1,?_,?_,?_⟩
  · rw [card_erase_of_mem one,size,pow_succ,mul_comm]
  · intro x hx pos
    exact (ne_of_mem_erase hx) (sq _ (mem_of_mem_erase hx) pos)
  · intro p pp
    let : Fact p.Prime := ⟨pp⟩
    have half := count_le_half F (chars p pp)
    have sub : negative (F.erase 1) p ⊆ negative F p := by
      intro x hx
      obtain ⟨he,bad⟩ := mem_negative.mp hx
      exact mem_negative.mpr ⟨mem_of_mem_erase he,bad⟩
    have bound := card_le_card sub
    rw [size,pow_succ] at half
    omega

end Green47SquareclassBudgetBlocks

#print axioms Green47SquareclassBudgetBlocks.feasible
#print axioms Green47SquareclassBudgetBlocks.count_le_half
#print axioms Green47SquareclassBudgetBlocks.power_block
