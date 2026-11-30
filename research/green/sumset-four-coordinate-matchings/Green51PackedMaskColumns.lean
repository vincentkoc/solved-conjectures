import Green51ParityMaskWeights

/-! # Packing the truth table for all six-site edge masks into bit columns -/

open scoped Pointwise

namespace Green51MatchingParityExtremum

def width : ℕ → ℕ
  | 0 => 1
  | w+1 => width w + width w

theorem width_eq (w : ℕ) : width w=2^w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [width,ih,pow_succ,Nat.mul_two]

def column : (w : ℕ) → ℕ → BitVec (width w)
  | 0,_ => 0
  | w+1,e => if e=w then (BitVec.allOnes (width w)) ++ (0 : BitVec (width w))
      else (column w e) ++ (column w e)

theorem column_read (w e n : ℕ) (hn : n< width w) :
    (column w e).getLsbD n = n.testBit e := by
  induction w generalizing n with
  | zero =>
    have eq : n=0 := by change n<1 at hn;omega
    simp [eq,column]
  | succ w ih =>
    change @BitVec.getLsbD (width w+width w)
      (if e=w then (BitVec.allOnes (width w)) ++ (0 : BitVec (width w)) else (column w e) ++ (column w e)) n = _
    have size := width_eq w
    have hi : n< width w+width w := hn
    by_cases low : n< width w
    · by_cases eq : e=w
      · subst e
        rw [if_pos rfl,BitVec.getLsbD_append,if_pos low,Nat.testBit_lt_two_pow (show n<2^w from size ▸ low)]
        simp
      · rw [if_neg eq,BitVec.getLsbD_append,if_pos low,ih n low]
    · let r := n-width w
      have small : r< width w := by dsimp [r];omega
      have rep : n=2^w+r := by dsimp [r];omega
      have sm : r<2^w := size ▸ small
      by_cases eq : e=w
      · subst e
        rw [if_pos rfl,BitVec.getLsbD_append,if_neg low,BitVec.getLsbD_allOnes]
        change decide (r< width w)=n.testBit w
        rw [show decide (r<width w) = true from decide_eq_true small,rep,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow sm]
        rfl
      · rw [if_neg eq,BitVec.getLsbD_append,if_neg low]
        change (column w e).getLsbD r = n.testBit e
        rw [ih r small]
        by_cases ew : e< w
        · rw [rep,Nat.testBit_two_pow_add_gt ew]
        · have powle : 2^(w+1)≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
          have hn2 : n<2^(w+1) := by rw [pow_succ];omega
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le _ _) hn2) powle),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hn2 powle)]

abbrev TruthTable := BitVec (width 15)

def memberTable : List Mask → TruthTable
  | [] => 0
  | x::xs => (BitVec.ofNat (width 15) (2^x.toNat)) ||| memberTable xs

theorem member_read (xs : List Mask) (u : Mask) :
    (memberTable xs).getLsbD u.toNat = decide (u∈xs) := by
  have small : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  induction xs with
  | nil => simp [memberTable]
  | cons x xs ih =>
    have indicator : (BitVec.ofNat (width 15) (2^x.toNat)).getLsbD u.toNat = decide (x=u) := by
      rw [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
      simp [small,BitVec.toNat_inj]
    simp [memberTable,indicator,ih,eq_comm]

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.width_eq
#print axioms Green51MatchingParityExtremum.column_read
#print axioms Green51MatchingParityExtremum.member_read
