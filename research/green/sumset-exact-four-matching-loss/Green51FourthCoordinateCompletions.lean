import Green51FourthCoordinateFrames
import Green51MatchingScoreWordFilters

/-! # Completing three fixed parity coordinates at a bounded total score -/

open scoped Pointwise

open Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

abbrev Frame := ℕ × ℕ × ℕ

def allFrames : List Frame := [(0,1,2),(0,5,14),(0,7,10),(1,4,9),(1,6,13),(2,3,8),(2,11,12),(3,4,5),(3,10,13),(4,7,12),(5,6,11),(6,7,8),(8,9,14),(9,10,11),(12,13,14)]

def complete (a b c : Mask) (start : TruthTable) : List Frame → TruthTable
  | [] => start
  | (i,j,k)::rest =>
    let live := start &&& frameWord a b c i j k
    if live=0 then 0 else complete a b c live rest

theorem completion_read (a b c d : Mask) (xs : List Frame) (s : TruthTable) :
    (complete a b c s xs).getLsbD d.toNat =
      (s.getLsbD d.toNat && xs.all (fun t => frame a b c d t.1 t.2.1 t.2.2)) := by
  induction xs generalizing s with
  | nil => simp [complete]
  | cons t rest ih =>
    obtain ⟨i,j,k⟩ := t
    simp only [complete,List.all_cons]
    split
    · rename_i off
      have bit := congrArg (fun x : TruthTable => x.getLsbD d.toNat) off
      simp only [BitVec.getLsbD_and,frame_read,BitVec.getLsbD_zero,decide_false,Bool.false_and] at bit
      rw [←Bool.and_assoc,bit]
      have zero : (0:TruthTable).getLsbD d.toNat = false := by simp [BitVec.getLsbD]
      rw [zero,Bool.false_and]
    · rw [ih,BitVec.getLsbD_and,frame_read,Bool.and_assoc]

def scan (a b c : Mask) (cutoff : ℕ) := complete a b c (below cutoff) allFrames

theorem scan_read (a b c d : Mask) (n : ℕ) :
    (scan a b c n).getLsbD d.toNat = (decide ((cost d).toNat< n) && admissible a b c d) := by
  simp only [scan,completion_read,below_read,allFrames,List.all_cons,List.all_nil,Bool.and_true,
    admissible,Bool.and_assoc]

theorem low_impossible {a b c d : Mask} {n : ℕ} (empty : scan a b c n=0)
    (ok : admissible a b c d=true) : n≤(cost d).toNat := by
  have x := scan_read a b c d n
  simp [empty,ok] at x
  omega

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.completion_read
#print axioms Green51ExactFourMatchingLoss.scan_read
#print axioms Green51ExactFourMatchingLoss.low_impossible
