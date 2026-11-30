import Green51FourParityTests
import Green51PackedMaskColumns

/-! # All compatible fourth coordinates on a single perfect matching -/

open scoped Pointwise

open Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

def gate (k : Bool → Bool → Bool → Bool → Bool) (a b c : Bool) (x : TruthTable) : TruthTable :=
  if k a b c false then (if k a b c true then BitVec.allOnes _ else ~~~x)
  else if k a b c true then x else 0

theorem gate_read (u : Mask) (k : Bool → Bool → Bool → Bool → Bool) (a b c : Bool) (x : TruthTable) :
    (gate k a b c x).getLsbD u.toNat = k a b c (x.getLsbD u.toNat) := by
  have sm : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  cases p : k a b c false <;> cases q : k a b c true <;> cases r : x.getLsbD u.toNat <;> simp [gate,p,q,r,sm] <;> simpa [sm] using r

private def ask (a b c : Mask) (fn : Mask → Bool) (k : Bool → Bool → Bool → Bool → Bool)
    (v : TruthTable) : TruthTable := gate k (fn a) (fn b) (fn c) v

def frameWord (a b c : Mask) (i j k : ℕ) : TruthTable :=
  let x := column 15 i
  let y := column 15 j
  let z := column 15 k
  ask a b c (fun u => u.getLsbD i) keep1 x &&&
  ask a b c (fun u => u.getLsbD j) keep1 y &&&
  ask a b c (fun u => u.getLsbD k) keep1 z &&&
  ask a b c (fun u => u.getLsbD i ^^ u.getLsbD j) keep2 (x ^^^ y) &&&
  ask a b c (fun u => u.getLsbD j ^^ u.getLsbD k) keep2 (y ^^^ z) &&&
  ask a b c (fun u => u.getLsbD i ^^ u.getLsbD k) keep2 (x ^^^ z) &&&
  ask a b c (fun u => u.getLsbD i ^^ u.getLsbD j ^^ u.getLsbD k) keep3 (x ^^^ y ^^^ z)

theorem frame_read (a b c d : Mask) (i j k : ℕ) :
    (frameWord a b c i j k).getLsbD d.toNat=frame a b c d i j k := by
  have sm : d.toNat < width 15 := by rw [width_eq];exact d.isLt
  simp only [frameWord,ask,BitVec.getLsbD_and,gate_read,BitVec.getLsbD_xor,
    column_read _ _ _ sm,BitVec.testBit_toNat,frame,onQuery]

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.gate_read
#print axioms Green51ExactFourMatchingLoss.frame_read
