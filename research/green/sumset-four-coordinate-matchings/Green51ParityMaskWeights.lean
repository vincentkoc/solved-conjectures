import Mathlib.Tactic

/-! # Edge masks and parity loss on the fifteen perfect matchings -/

open scoped Pointwise

namespace Green51MatchingParityExtremum

abbrev Mask := BitVec 15

def loss3 (a b c : Bool) : BitVec 8 :=
  if a then (if b then (if c then 1 else 2) else (if c then 2 else 0))
  else (if b then (if c then 2 else 0) else (if c then 0 else 3))

def cost (u : Mask) : BitVec 8 :=
  loss3 (u.getLsbD 0) (u.getLsbD 1) (u.getLsbD 2) +
    loss3 (u.getLsbD 0) (u.getLsbD 5) (u.getLsbD 14) +
    loss3 (u.getLsbD 0) (u.getLsbD 7) (u.getLsbD 10) +
    loss3 (u.getLsbD 1) (u.getLsbD 4) (u.getLsbD 9) +
    loss3 (u.getLsbD 1) (u.getLsbD 6) (u.getLsbD 13) +
    loss3 (u.getLsbD 2) (u.getLsbD 3) (u.getLsbD 8) +
    loss3 (u.getLsbD 2) (u.getLsbD 11) (u.getLsbD 12) +
    loss3 (u.getLsbD 3) (u.getLsbD 4) (u.getLsbD 5) +
    loss3 (u.getLsbD 3) (u.getLsbD 10) (u.getLsbD 13) +
    loss3 (u.getLsbD 4) (u.getLsbD 7) (u.getLsbD 12) +
    loss3 (u.getLsbD 5) (u.getLsbD 6) (u.getLsbD 11) +
    loss3 (u.getLsbD 6) (u.getLsbD 7) (u.getLsbD 8) +
    loss3 (u.getLsbD 8) (u.getLsbD 9) (u.getLsbD 14) +
    loss3 (u.getLsbD 9) (u.getLsbD 10) (u.getLsbD 11) +
    loss3 (u.getLsbD 12) (u.getLsbD 13) (u.getLsbD 14)

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.loss3
#print axioms Green51MatchingParityExtremum.cost
