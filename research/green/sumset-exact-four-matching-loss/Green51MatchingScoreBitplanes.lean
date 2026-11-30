import Green51PackedParityCounter

/-! # An exact bit-parallel score for every edge marking -/

open scoped Pointwise

open Finset Green51MatchingFrequency Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

def number (u : Mask) : List TruthTable → ℕ
  | [] => 0
  | x::xs => (x.getLsbD u.toNat).toNat+2*number u xs

def bump (d : TruthTable) : List TruthTable → List TruthTable
  | [] => [d]
  | x::xs => (x ^^^ d)::bump (x &&& d) xs

theorem read_increment (u : Mask) (d : TruthTable) (xs : List TruthTable) :
    number u (bump d xs) = number u xs+(d.getLsbD u.toNat).toNat := by
  induction xs generalizing d with
  | nil => simp [bump,number]
  | cons x xs ih =>
    simp only [bump,number,ih,BitVec.getLsbD_xor,BitVec.getLsbD_and]
    cases x.getLsbD u.toNat <;> cases d.getLsbD u.toNat <;> simp <;> omega

def addTwos (d : TruthTable) : List TruthTable → List TruthTable
  | [] => [0,d]
  | x::xs => x::bump d xs

theorem read_twos (u : Mask) (d : TruthTable) (xs : List TruthTable) :
    number u (addTwos d xs) = number u xs+2*(d.getLsbD u.toNat).toNat := by
  cases xs <;> simp [addTwos,number,read_increment] <;> omega

def plusRow (a b c : TruthTable) (xs : List TruthTable) : List TruthTable :=
  bump ((a &&& b &&& c) ||| ~~~(a ||| b ||| c)) (addTwos (~~~(a ^^^ b ^^^ c)) xs)

theorem read_score (u : Mask) (a b c : TruthTable) (xs : List TruthTable) :
    number u (plusRow a b c xs) = number u xs+
      (loss3 (a.getLsbD u.toNat) (b.getLsbD u.toNat) (c.getLsbD u.toNat)).toNat := by
  have sm : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  simp only [plusRow,read_increment,read_twos,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_xor,decide_eq_true sm,Bool.true_and]
  cases a.getLsbD u.toNat <;> cases b.getLsbD u.toNat <;> cases c.getLsbD u.toNat <;> simp [loss3] <;> omega

def collect : List Factor → List TruthTable
  | [] => []
  | b::bs => plusRow (column 15 (edgeIndex (edgeAt b 0))) (column 15 (edgeIndex (edgeAt b 1)))
      (column 15 (edgeIndex (edgeAt b 2))) (collect bs)

private theorem collect_correct (u : Mask) (bs : List Factor) :
    number u (collect bs) = (bs.map (fun b => (rowCost u b).toNat)).sum := by
  have sm : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [collect,read_score,ih,column_read _ _ _ sm,BitVec.testBit_toNat,List.map_cons,List.sum_cons]
    exact Nat.add_comm _ _

def planes := collect (List.finRange 15)

theorem exact_score (u : Mask) : number u planes = (cost u).toNat := by
  rw [planes,collect_correct,total_cost]
  rfl

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.read_increment
#print axioms Green51ExactFourMatchingLoss.read_twos
#print axioms Green51ExactFourMatchingLoss.read_score
#print axioms Green51ExactFourMatchingLoss.exact_score
