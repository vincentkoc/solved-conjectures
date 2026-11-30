import Green51ParityMaskWeights
import Green51PrivateBiasBalance

/-! # The bit-mask score equals the rational private occupancy penalty -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings Green51MatchingFrequency
open scoped BigOperators
namespace Green51MatchingParityExtremum

def edgeIndex (e : Edge) : ℕ := 3*e.1.val+e.2.val

def encode (H : Finset Edge) : Mask := BitVec.ofBoolListLE [
    decide ((0,0)∈H),
    decide ((0,1)∈H),
    decide ((0,2)∈H),
    decide ((1,0)∈H),
    decide ((1,1)∈H),
    decide ((1,2)∈H),
    decide ((2,0)∈H),
    decide ((2,1)∈H),
    decide ((2,2)∈H),
    decide ((3,0)∈H),
    decide ((3,1)∈H),
    decide ((3,2)∈H),
    decide ((4,0)∈H),
    decide ((4,1)∈H),
    decide ((4,2)∈H)]

theorem read_encode (H : Finset Edge) (e : Edge) :
    (encode H).getLsbD (edgeIndex e) = decide (e∈H) := by
  obtain ⟨i,j⟩ := e
  fin_cases i <;> fin_cases j <;> rw [encode,BitVec.getLsbD_ofBoolListLE] <;> rfl

def rowCost (u : Mask) (b : Factor) : BitVec 8 :=
  loss3 (u.getLsbD (edgeIndex (edgeAt b 0))) (u.getLsbD (edgeIndex (edgeAt b 1)))
    (u.getLsbD (edgeIndex (edgeAt b 2)))

private theorem row_bound (u : Mask) (b : Factor) : (rowCost u b).toNat≤3 := by
  unfold rowCost
  generalize u.getLsbD (edgeIndex (edgeAt b 0)) = a
  generalize u.getLsbD (edgeIndex (edgeAt b 1)) = c
  generalize u.getLsbD (edgeIndex (edgeAt b 2)) = d
  cases a <;> cases c <;> cases d <;> decide

private theorem cost_as_sum (u : Mask) : cost u = ∑ b, rowCost u b := by
  simp only [Factor,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold cost rowCost
  simp only [add_assoc]
  rfl

theorem total_cost (u : Mask) : (cost u).toNat = ∑ b, (rowCost u b).toNat := by
  have lift (s : Finset Factor) : BitVec.ofNat 8 (∑ b∈s, (rowCost u b).toNat) = ∑ b∈s,rowCost u b := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi,sum_insert hi,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,ih]
  have bound := sum_le_sum (s:=univ) fun b _ => row_bound u b
  have lt : ∑ b, (rowCost u b).toNat < 2^8 := by
    simpa [Factor] using lt_of_le_of_lt bound (show (∑ _b : Factor, 3:ℕ)<2^8 by decide)
  rw [cost_as_sum,← lift,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

private theorem hits_three (H : Finset Edge) (b : Factor) :
    hits H b = (if edgeAt b 0∈H then (1:ℤ) else 0) + (if edgeAt b 1∈H then 1 else 0) +
      (if edgeAt b 2∈H then 1 else 0) := by
  have eq : (∑ e∈matching b, if e∈H then (1:ℤ) else 0) = ∑ j, if edgeAt b j∈H then (1:ℤ) else 0 := by
    rw [matching,sum_image (fun j _ k _ h => edgeAt_inj _ _ _ h)]
  calc
    _ = ∑ e∈matching b, if e∈H then (1:ℤ) else 0 := by simp [hits,factorEntry,Finset.filter_mem_eq_inter,inter_comm]
    _ = _ := eq.trans (by simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc];rfl)

private theorem score_row (H : Finset Edge) (b : Factor) :
    (∑ s, paritySign H (b,s)) = -5 + 4*((rowCost (encode H) b).toNat:ℤ) := by
  rw [signed_row,hits_three,rowCost]
  simp only [read_encode]
  by_cases a : edgeAt b 0∈H <;> by_cases c : edgeAt b 1∈H <;> by_cases d : edgeAt b 2∈H <;>
    norm_num [a,c,d,loss3] <;> decide

theorem encoded_penalty (H : Finset Edge) : penalty H = 2*((cost (encode H)).toNat:ℚ)/105 := by
  have raw : (∑ x : Choice, paritySign H x) = -75 + 4*((cost (encode H)).toNat:ℤ) := by
    rw [Fintype.sum_prod_type,total_cost]
    simp only [score_row,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_sum]
    norm_num [Factor]
  have count : Fintype.card Choice = 105 := by decide
  rw [penalty,bias,Fintype.expect_eq_sum_div_card,count,←Int.cast_sum,raw]
  push_cast
  ring

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.read_encode
#print axioms Green51MatchingParityExtremum.total_cost
#print axioms Green51MatchingParityExtremum.encoded_penalty
