import CunninghamJonesQuinticRootArithmetic

/-! Evaluate a bivariate integral expression in the successive monic
quotient presentations used by the quintic and its sextic. -/
namespace CunninghamChain.QuinticRunge

def atList {A : Type*} (op : Ops A) (x : A) (l : List A) : A :=
  l.foldr (fun a z => op.add a (op.mul x z)) (op.num 0)

def atInt {A : Type*} (op : Ops A) (x : A) (l : List ℤ) : A := atList op x (l.map op.num)

def atTwo {A : Type*} (op : Ops A) (m y : A) (l : List (List ℤ)) : A :=
  atList op y (l.map (atInt op m))

theorem eval_list {A K : Type*} [CommRing K] {op : Ops A} {v : A→K}
    (ev : Evaluation op v) (x : A) (l : List A) :
    v (atList op x l)=horner v (v x) l := by
  induction l with
  | nil => simpa [atList,horner] using ev.num 0
  | cons a l ih => change v (op.add a (op.mul x (atList op x l)))=_
                   rw [ev.add,ev.mul,ih];rfl

theorem eval_int {A K : Type*} [CommRing K] {op : Ops A} {v : A→K}
    (ev : Evaluation op v) (x : A) (l : List ℤ) :
    v (atInt op x l)=horner (fun a : ℤ => (a:K)) (v x) l := by
  rw [atInt,eval_list ev]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,horner,ev.num,ih]

theorem eval_two {A K : Type*} [CommRing K] {op : Ops A} {v : A→K}
    (ev : Evaluation op v) (m y : A) (l : List (List ℤ)) :
    v (atTwo op m y l)=horner (horner (fun a : ℤ => (a:K)) (v m)) (v y) l := by
  rw [atTwo,eval_list ev]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,horner,eval_int ev,ih]

def variableRep {A : Type*} (op : Ops A) : List A := [op.num 0,op.num 1]

theorem variable_value {A K : Type*} [CommRing K] {op : Ops A} {v : A→K}
    (ev : Evaluation op v) (x : K) : horner v x (variableRep op)=x := by simp [variableRep,horner,ev.num]

theorem constant_value {A K : Type*} [CommRing K] (v : A→K) (x : K) (c : A) :
    horner v x [c]=v c := by simp [horner]

/-- A lower bound at one integer propagates when all inner Horner evaluations
there are nonnegative. -/
def lowerValue (B : ℤ) : List ℤ → Option ℤ
  | [] => some 0
  | a::l => do
    let v ← lowerValue B l
    if 0 ≤ v then some (a+B*v) else none

theorem lower_value {B m zh : ℤ} (bp : 0 ≤ B) (hm : B ≤ m) (l : List ℤ)
    (h : lowerValue B l=some zh) : zh ≤ horner id m l := by
  induction l generalizing zh with
  | nil => simpa [lowerValue,horner] using le_of_eq (Option.some.inj h).symm
  | cons a l ih =>
    cases hh : lowerValue B l with
    | none => simp [lowerValue,hh] at h
    | some z =>
      by_cases hz : 0 ≤ z
      · simp [lowerValue,hh,hz] at h
        rw [←h]
        exact add_le_add_right (mul_le_mul hm (ih hh) hz (bp.trans hm)) _
      · simp [lowerValue,hh,hz] at h

theorem integer_add (m : ℤ) (a b : List ℤ) :
    horner id m (addCoeffs integerOps a b)=horner id m a+horner id m b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,horner]
  | cons a l ih =>
    cases b with
    | nil => simp [addCoeffs,horner]
    | cons b t => simp only [addCoeffs,horner,ih,id_eq];change a+b+m*(_+_)=(a+m*_)+(b+m*_);ring

theorem horner_neg (m : ℤ) (l : List ℤ) : horner id m (l.map Neg.neg) = -horner id m l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp only [List.map_cons,horner,id_eq,ih];ring

theorem abs_horner (l : List ℤ) {m : ℤ} (hm : 0 ≤ m) :
    |horner id m l| ≤ horner id m (l.map abs) := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    simp only [List.map_cons,horner,id_eq]
    calc
      _ ≤ |a| + |m*horner id m l| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hm];gcongr

#print axioms eval_two
#print axioms lower_value
end CunninghamChain.QuinticRunge
