import Green51ParityMaskWeights
import Green51MatchingFrameWeights

/-! # Testing expansion in four parity coordinates -/

open scoped Pointwise

namespace Green51MatchingParityExtremum

def keep1 (p q r s : Bool) := p || q || r || s
def keep2 (p q r s : Bool) := (p && (q || r || s)) || (q && (r || s)) || (r && s)
def keep3 (p q r s : Bool) := (p && q && (r || s)) || (r && s && (p || q))

def onQuery (a b c d : Mask) (read : Mask → Bool) (keep : Bool → Bool → Bool → Bool → Bool) : Bool :=
  keep (read a) (read b) (read c) (read d)

def frame (a b c d : Mask) (i j k : ℕ) : Bool :=
  onQuery a b c d (fun u => u.getLsbD i) keep1 &&
  onQuery a b c d (fun u => u.getLsbD j) keep1 &&
  onQuery a b c d (fun u => u.getLsbD k) keep1 &&
  onQuery a b c d (fun u => u.getLsbD i ^^ u.getLsbD j) keep2 &&
  onQuery a b c d (fun u => u.getLsbD j ^^ u.getLsbD k) keep2 &&
  onQuery a b c d (fun u => u.getLsbD i ^^ u.getLsbD k) keep2 &&
  onQuery a b c d (fun u => u.getLsbD i ^^ u.getLsbD j ^^ u.getLsbD k) keep3

def admissible (a b c d : Mask) : Bool :=
  frame a b c d 0 1 2 &&
  frame a b c d 0 5 14 &&
  frame a b c d 0 7 10 &&
  frame a b c d 1 4 9 &&
  frame a b c d 1 6 13 &&
  frame a b c d 2 3 8 &&
  frame a b c d 2 11 12 &&
  frame a b c d 3 4 5 &&
  frame a b c d 3 10 13 &&
  frame a b c d 4 7 12 &&
  frame a b c d 5 6 11 &&
  frame a b c d 6 7 8 &&
  frame a b c d 8 9 14 &&
  frame a b c d 9 10 11 &&
  frame a b c d 12 13 14

private theorem keep_one (a b c d : Bool) :
    keep1 a b c d=true ↔ 1≤ a.toNat+b.toNat+c.toNat+d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem keep_two (a b c d : Bool) :
    keep2 a b c d=true ↔ 2≤ a.toNat+b.toNat+c.toNat+d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem keep_three (a b c d : Bool) :
    keep3 a b c d=true ↔ 3≤ a.toNat+b.toNat+c.toNat+d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem frame_of_weights (u : Fin 4 → Mask) (a b c : ℕ)
    (h : frameWeights ![fun i => (u i).getLsbD a, fun i => (u i).getLsbD b, fun i => (u i).getLsbD c]) :
    frame (u 0) (u 1) (u 2) (u 3) a b c=true := by
  simp only [frame,onQuery,Bool.and_eq_true,keep_one,keep_two,keep_three,and_assoc]
  exact h

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.frame_of_weights
