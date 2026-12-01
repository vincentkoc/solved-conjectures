import CunninghamJonesQuinticArithmeticLaws
import CunninghamJonesQuinticResolventData

/-! Dummit's quartic expression, reduced in the splitting algebra of
the Jones quintic. The three relations are its successive monic
divided differences at the first four roots. -/
namespace CunninghamChain.QuinticRunge

def rel4 {A : Type*} (op : Ops A) (a : A) : List A :=
  [op.mul (op.num (-1)) (atInt op a [1,1,1,1,1]),
   op.mul (op.num (-1)) (atInt op a [1,1,1,1]),
   op.mul (op.num (-1)) (atInt op a [1,1,1]),
   op.mul (op.num (-1)) (atInt op a [1,1])]

def rel3 {A : Type*} (op : Ops A) (a b : A) : List A :=
  [op.mul (op.num (-1)) (atList op b [atInt op a [1,1,1,1],
    atInt op a [1,1,1],
    atInt op a [1,1],
    atInt op a [1]]),
   op.mul (op.num (-1)) (atList op b [atInt op a [1,1,1],
    atInt op a [1,1],
    atInt op a [1]]),
   op.mul (op.num (-1)) (atList op b [atInt op a [1,1],
    atInt op a [1]])]

def rel2 {A : Type*} (op : Ops A) (a b c : A) : List A :=
  [op.mul (op.num (-1)) (atList op c [atList op b [atInt op a [1,1,1],
    atInt op a [1,1],
    atInt op a [1]],
    atList op b [atInt op a [1,1],
    atInt op a [1]],
    atList op b [atInt op a [1]]]),
   op.mul (op.num (-1)) (atList op c [atList op b [atInt op a [1,1],
    atInt op a [1]],
    atList op b [atInt op a [1]]])]

def ringOps (K : Type*) [CommRing K] : Ops K := ⟨Int.cast,(·+·),(·*·),fun _ => false⟩

def pentagon {A : Type*} (op : Ops A) (a b c d e : A) : A :=
  (op.add (op.mul (op.mul a a) (op.add (op.mul b e) (op.mul c d))) (op.add (op.mul (op.mul b b) (op.add (op.mul c a) (op.mul d e))) (op.add (op.mul (op.mul c c) (op.add (op.mul d b) (op.mul e a))) (op.add (op.mul (op.mul d d) (op.add (op.mul e c) (op.mul a b))) (op.mul (op.mul e e) (op.add (op.mul a d) (op.mul b c)))))))

def fifth {A : Type*} (op : Ops A) (a b c d : A) :=
  op.mul (op.num (-1)) (op.add (op.num 1) (op.add a (op.add b (op.add c d))))

def shiftAt {A : Type*} (op : Ops A) (a : A) := atInt op a [0,-1,-1,-1,-1,-1]

abbrev oa := polyOps integerOps none
def ar := variableRep integerOps
abbrev ob := polyOps oa (some (rel4 oa ar))
def br := variableRep oa
abbrev oc := polyOps ob (some (rel3 ob [ar] br))
def cr := variableRep ob
abbrev od := polyOps oc (some (rel2 oc [[ar]] [br] cr))
def dr := variableRep oc
def er := fifth od [[[ar]]] [[br]] [cr] dr
def thetaR := pentagon od [[[ar]]] [[br]] [cr] dr er

theorem rel4_value {A K : Type*} [CommRing K] {op : Ops A} {v : A→K} (ev : Evaluation op v) (a : A) :
    (rel4 op a).map v=rel4 (ringOps K) (v a) := by
  simp [rel4,ev.mul,ev.add,ev.num,ringOps,atInt,atList]

theorem rel3_value {A K : Type*} [CommRing K] {op : Ops A} {v : A→K} (ev : Evaluation op v) (a b : A) :
    (rel3 op a b).map v=rel3 (ringOps K) (v a) (v b) := by
  simp [rel3,ev.mul,ev.add,ev.num,ringOps,atInt,atList]

theorem rel2_value {A K : Type*} [CommRing K] {op : Ops A} {v : A→K} (ev : Evaluation op v) (a b c : A) :
    (rel2 op a b c).map v=rel2 (ringOps K) (v a) (v b) (v c) := by
  simp [rel2,ev.mul,ev.add,ev.num,ringOps,atInt,atList]

#print axioms rel4_value
#print axioms rel3_value
#print axioms rel2_value
end CunninghamChain.QuinticRunge
