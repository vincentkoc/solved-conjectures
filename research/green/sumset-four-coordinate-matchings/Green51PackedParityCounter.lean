import Green51PackedMaskColumns
import Green51EncodedMatchingBias

/-! # A kernel-evaluable parallel counter for the parity scores of every mask -/

open scoped Pointwise

open Finset Green51MatchingFrequency
namespace Green51MatchingParityExtremum

structure Counter where
  ones : TruthTable
  twos : TruthTable
  fours : TruthTable
  overflow : TruthTable

def zeroCount : Counter := ⟨0,0,0,0⟩

def value (s : Counter) (u : Mask) : ℕ :=
  if s.overflow.getLsbD u.toNat then 8 else
    (s.ones.getLsbD u.toNat).toNat + 2*(s.twos.getLsbD u.toNat).toNat + 4*(s.fours.getLsbD u.toNat).toNat

/-- Add the two bits of the score for one perfect matching, retaining overflow above seven. -/
def addRow (s : Counter) (a b c : TruthTable) : Counter :=
  let ones := (a &&& b &&& c) ||| ~~~(a ||| b ||| c)
  let twos := ~~~(a ^^^ b ^^^ c)
  let carry := s.ones &&& ones
  let next := s.twos ^^^ twos
  let carryFour := (s.twos &&& twos) ||| (carry &&& next)
  ⟨s.ones ^^^ ones,next ^^^ carry,s.fours ^^^ carryFour,s.overflow ||| (s.fours &&& carryFour)⟩

theorem count_step (s : Counter) (a b c : TruthTable) (u : Mask) :
    value (addRow s a b c) u =
    min 8 (value s u + (loss3 (a.getLsbD u.toNat) (b.getLsbD u.toNat) (c.getLsbD u.toNat)).toNat) := by
  have small : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  simp only [value,addRow,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,
    decide_eq_true small,Bool.true_and]
  generalize a.getLsbD u.toNat = i
  generalize b.getLsbD u.toNat = j
  generalize c.getLsbD u.toNat = k
  generalize s.ones.getLsbD u.toNat = x
  generalize s.twos.getLsbD u.toNat = y
  generalize s.fours.getLsbD u.toNat = z
  generalize s.overflow.getLsbD u.toNat = h
  cases i <;> cases j <;> cases k <;> cases x <;> cases y <;> cases z <;> cases h <;> decide

def tally : List Factor → Counter
  | [] => zeroCount
  | b::bs => addRow (tally bs) (column 15 (edgeIndex (edgeAt b 0))) (column 15 (edgeIndex (edgeAt b 1)))
      (column 15 (edgeIndex (edgeAt b 2)))

theorem count_rows (bs : List Factor) (u : Mask) :
    value (tally bs) u = min 8 ((bs.map fun b => (rowCost u b).toNat).sum) := by
  have small : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  induction bs with
  | nil => simp [value,tally,zeroCount]
  | cons b bs ih =>
    simp only [tally,count_step,ih,List.map_cons,List.sum_cons,column_read _ _ _ small,BitVec.testBit_toNat]
    change min 8 (min 8 _ + (rowCost u b).toNat) = _
    omega

def allRows : Counter := tally (List.finRange 15)

theorem final_count (u : Mask) : value allRows u = min 8 (cost u).toNat := by
  rw [allRows,count_rows,total_cost]
  congr 1

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.count_step
#print axioms Green51MatchingParityExtremum.count_rows
#print axioms Green51MatchingParityExtremum.final_count
