import CunninghamJonesFullTowerPacking
import Mathlib.NumberTheory.PrimeCounting

/-! Bound all eligible prime-power degrees at once. The linear powers cost one prime count,
while all higher powers together contribute only a three-quarter power of the degree cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical
noncomputable section

def fullFailures (J T : ℕ) := (failures J T).filter fun z =>
  ∃ q e : ℕ, fullBase q ∧ 0<e ∧ q^e=z.1

theorem mem_fullFailures {j t J T : ℕ} : (j,t)∈fullFailures J T ↔
    (1≤j ∧ j≤J) ∧ t≤T ∧ bad t j ∧ ∃ q e : ℕ,fullBase q ∧ 0<e ∧ q^e=j := by
  simp only [fullFailures,mem_filter,mem_failures]
  tauto

theorem full_powers_count {u : ℕ} (up : 0<u) (T : ℕ) :
    (fullFailures (u^4) T).card ≤ maskBudget (u^4) T * (2*(u^4).primeCounting+36*u^3) := by
  let J := u^4
  let K := maskBudget J T
  let A := J.primesLE.filter fullBase
  let B := (range 16).filter fullBase
  let C := (range (u^2+1)).filter (fun q => fullBase q ∧ 16≤q)
  let one (q : ℕ) := (exceptional q T).image (Prod.mk q)
  let block (q : ℕ) := fullBlock q J T
  have cover : fullFailures J T ⊆ (A.biUnion one ∪ B.biUnion block) ∪ C.biUnion block := by
    rintro ⟨j,t⟩ h
    obtain ⟨⟨_,jl⟩,ht,bad,⟨q,e,ok,ep,eq⟩⟩ := mem_fullFailures.mp h
    subst j
    have member : (q^e,t)∈block q := by
      refine mem_biUnion.mpr ⟨e, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le ok.1.one_lt jl)),?_⟩
      exact mem_image.mpr ⟨t,by simpa [exceptional] using And.intro ht bad,rfl⟩
    by_cases single : e=1
    · subst e
      simp only [pow_one] at *
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨q,
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨jl,ok.1⟩,ok⟩,
        mem_image.mpr ⟨t,by simpa [exceptional] using And.intro ht bad,rfl⟩⟩))
    by_cases sm : q<16
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr sm,ok⟩,member⟩))
    have qq : q^2≤(u^2)^2 := (Nat.pow_le_pow_right ok.1.pos (by omega : 2≤e)).trans (by simpa [J,←pow_mul] using jl)
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp qq)),ok,by omega⟩,member⟩)
  have one_count (q) (hq : q∈A) : (one q).card ≤ K*2 := by
    obtain ⟨h,ok⟩ := mem_filter.mp hq
    have ql := Nat.le_of_mem_primesLE h
    apply card_image_le.trans
    have f := full_local_count ok 1 T
    simp only [pow_one] at f
    apply f.trans
    dsimp [K,maskBudget];gcongr
  have a : (A.biUnion one).card ≤ K*2*J.primeCounting := by
    apply (card_biUnion_le.trans (sum_le_sum one_count)).trans
    simp only [sum_const,nsmul_eq_mul]
    have c := (card_filter_le J.primesLE fullBase).trans_eq (Nat.primesLE_card_eq_primeCounting _)
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (K*2) c
  have b : (B.biUnion block).card ≤ 16*(K*(2*u^3)) := by
    have f (q) (mem : q∈B) : (block q).card ≤ K*(2*u^3) := by
      have ok := (mem_filter.mp mem).2
      exact (full_block_count ok (pow_pos up 4) T).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fourth_height_weight ok up)))
    apply (card_biUnion_le.trans (sum_le_sum f)).trans
    simp only [sum_const,nsmul_eq_mul]
    apply Nat.mul_le_mul_right _
    exact (card_filter_le _ _).trans_eq (card_range _)
  have c : (C.biUnion block).card ≤ (u^2+1)*(K*(2*u)) := by
    have f (q) (mem : q∈C) : (block q).card ≤ K*(2*u) := by
      obtain ⟨ok,large⟩ := (mem_filter.mp mem).2
      exact (full_block_count ok (pow_pos up 4) T).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (large_base_weight large up)))
    apply (card_biUnion_le.trans (sum_le_sum f)).trans
    simp only [sum_const,nsmul_eq_mul]
    apply Nat.mul_le_mul_right _
    exact (card_filter_le _ _).trans_eq (card_range _)
  have total := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add a b)) c))
  change (fullFailures J T).card ≤ K*(2*J.primeCounting+36*u^3)
  have low := Nat.mul_le_mul_left (2*K) (Nat.le_self_pow (by decide : 3≠0) u)
  nlinarith only [total,low]

#print axioms full_powers_count
end
end CunninghamChain.JonesFactorCounting
