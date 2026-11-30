import Green51MatchingScoreBitplanes
import Green51SixPairBitMasks

/-! # Bit tables for score thresholds and the first three columns -/

open scoped Pointwise

open Finset Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

def sameNumber : List TruthTable → ℕ → TruthTable
  | [],n => if n=0 then BitVec.allOnes _ else 0
  | x::xs,n => (if n%2=1 then x else ~~~x) &&& sameNumber xs (n/2)

private theorem bool_read (b : Bool) (p : Prop) [Decidable p] (h : b=true ↔ p) : b=decide p := by
  cases b <;> by_cases hp : p <;> simp_all

theorem equal_iff (u : Mask) (xs : List TruthTable) (n : ℕ) :
    (sameNumber xs n).getLsbD u.toNat=true ↔ number u xs=n := by
  have sm : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  induction xs generalizing n with
  | nil =>
    by_cases h : n=0 <;> simp [sameNumber,number,h,eq_comm,sm]
  | cons x xs ih =>
    simp only [sameNumber,BitVec.getLsbD_and,Bool.and_eq_true,ih,number]
    by_cases h : n%2=1 <;> simp only [h,if_true,if_false,BitVec.getLsbD_not,decide_eq_true sm,Bool.true_and] <;>
      cases e : x.getLsbD u.toNat <;> simp <;> omega

theorem equal_read (u : Mask) (xs : List TruthTable) (n : ℕ) :
    (sameNumber xs n).getLsbD u.toNat = decide (number u xs=n) :=
  bool_read _ _ (equal_iff u xs n)

def below : ℕ → TruthTable
  | 0 => 0
  | k+1 => sameNumber planes k ||| below k

theorem below_read (u : Mask) (n : ℕ) : (below n).getLsbD u.toNat = decide ((cost u).toNat<n) := by
  apply bool_read
  induction n with
  | zero => simp [below]
  | succ n ih =>
    simp only [below,BitVec.getLsbD_or,Bool.or_eq_true,equal_iff,exact_score,ih]
    omega

private theorem nine_table : below 9=memberTable cheap := by decide +kernel

theorem small_third (u : Mask) (h : (cost u).toNat < 9) : u∈cheap := by
  have r := below_read u 9
  rw [nine_table,member_read,decide_eq_true h] at r
  exact of_decide_eq_true r

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.equal_iff
#print axioms Green51ExactFourMatchingLoss.equal_read
#print axioms Green51ExactFourMatchingLoss.below_read
#print axioms Green51ExactFourMatchingLoss.small_third
