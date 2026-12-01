import Mathlib

/-! Arithmetic on coefficient lists, with an optional monic relation for
the new variable. Evaluation works in every commutative ring. -/
namespace CunninghamChain.QuinticRunge
universe u v

structure Ops (A : Type u) where
  num : ℤ → A
  add : A → A → A
  mul : A → A → A
  zeroTest : A → Bool

def integerOps : Ops ℤ := ⟨id,(·+·),(·*·),(·==0)⟩

structure Evaluation {A : Type u} {K : Type v} [CommRing K]
    (op : Ops A) (v : A → K) : Prop where
  num : ∀ n,v (op.num n)=n
  add : ∀ a b,v (op.add a b)=v a+v b
  mul : ∀ a b,v (op.mul a b)=v a*v b
  zero : ∀ a,op.zeroTest a=true → v a=0

theorem integer_evaluation (K : Type*) [CommRing K] :
    Evaluation integerOps (fun a : ℤ => (a:K)) := by
  refine ⟨fun _ => rfl,Int.cast_add,Int.cast_mul,?_⟩
  intro a h
  change (a==0)=true at h
  simp only [beq_iff_eq] at h
  simp [h]

def horner {A K : Type*} [CommRing K] (v : A → K) (x : K) : List A → K
  | [] => 0
  | a::l => v a+x*horner v x l

def addCoeffs {A : Type*} (op : Ops A) : List A → List A → List A
  | [],b => b
  | a,[] => a
  | a::l,b::t => op.add a b::addCoeffs op l t

def scaleCoeffs {A : Type*} (op : Ops A) (a : A) (l : List A) : List A :=
  if op.zeroTest a then [] else l.map (op.mul a)

def shiftCoeffs {A : Type*} (op : Ops A) (relation : Option (List A)) (l : List A) : List A :=
  match l,relation with
  | [],_ => []
  | _::_,none => op.num 0::l
  | _::_,some r =>
    if l.length=r.length then
      addCoeffs op (op.num 0::l.dropLast) (scaleCoeffs op (l.getLastD (op.num 0)) r)
    else op.num 0::l

def mulCoeffs {A : Type*} (op : Ops A) (r : Option (List A)) (a b : List A) : List A :=
  a.foldr (fun x v => addCoeffs op (scaleCoeffs op x b) (shiftCoeffs op r v)) []

def polyOps {A : Type*} (op : Ops A) (r : Option (List A)) : Ops (List A) where
  num n := if n=0 then [] else [op.num n]
  add := addCoeffs op
  mul := mulCoeffs op r
  zeroTest l := l.all op.zeroTest

private theorem eval_add {A K : Type*} [CommRing K] {op : Ops A} {v : A → K}
    (ev : Evaluation op v) (x : K) (a b : List A) :
    horner v x (addCoeffs op a b)=horner v x a+horner v x b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,horner]
  | cons a l ih =>
    cases b with
    | nil => simp [addCoeffs,horner]
    | cons b t => simp only [addCoeffs,horner,ev.add,ih]; ring

private theorem eval_scale {A K : Type*} [CommRing K] {op : Ops A} {v : A → K}
    (ev : Evaluation op v) (x : K) (a : A) (l : List A) :
    horner v x (scaleCoeffs op a l)=v a*horner v x l := by
  unfold scaleCoeffs
  split
  · simp [horner,ev.zero _ ‹_›]
  · induction l with
    | nil => simp [horner]
    | cons b l ih => simp only [List.map_cons,horner,ev.mul,ih];ring

theorem horner_append {A K : Type*} [CommRing K] (v : A → K) (x : K) (a b : List A) :
    horner v x (a++b)=horner v x a+x^a.length*horner v x b := by
  induction a with
  | nil => simp [horner]
  | cons h t ih => simp only [List.cons_append,List.length_cons,horner,ih,pow_succ];ring

def Satisfies {A K : Type*} [CommRing K] (v : A → K) (x : K) : Option (List A) → Prop
  | none => True
  | some r => x^r.length=horner v x r

private theorem eval_shift {A K : Type*} [CommRing K] {op : Ops A} {v : A → K}
    (ev : Evaluation op v) (x : K) (r : Option (List A)) (rel : Satisfies v x r) (l : List A) :
    horner v x (shiftCoeffs op r l)=x*horner v x l := by
  cases l with
  | nil => simp [shiftCoeffs,horner]
  | cons a l =>
    cases r with
    | none => simp [shiftCoeffs,horner,ev.num]
    | some r =>
      simp only [shiftCoeffs]
      split
      · rename_i len
        let b := a::l
        have splitLast (w : List A) (hn : w≠[]) : w.dropLast++[w.getLastD (op.num 0)]=w := by
          induction w using List.reverseRecOn with
          | nil => contradiction
          | append_singleton l y => simp
        have eq := splitLast b (by simp [b])
        have exp : b.dropLast.length+1=r.length := by simpa [b] using len
        change x^r.length=horner v x r at rel
        change horner v x (addCoeffs op (op.num 0::b.dropLast) (scaleCoeffs op (b.getLastD (op.num 0)) r)) =
          x*horner v x b
        have he := congrArg (horner v x) eq
        simp only [horner_append,horner,mul_zero,add_zero] at he
        rw [eval_add ev,eval_scale ev,←he]
        simp only [horner,ev.num,Int.cast_zero,zero_add]
        rw [←rel,←exp,pow_succ]
        ring
      · simp [horner,ev.num]

theorem poly_evaluation {A K : Type*} [CommRing K] {op : Ops A} {v : A → K}
    (ev : Evaluation op v) (x : K) (r : Option (List A)) (rel : Satisfies v x r) :
    Evaluation (polyOps op r) (horner v x) := by
  refine ⟨?_,eval_add ev x,?_,?_⟩
  · intro n
    by_cases h : n=0 <;> simp [polyOps,h,horner,ev.num]
  · intro a b
    change horner v x (mulCoeffs op r a b)=_
    unfold mulCoeffs
    induction a with
    | nil => simp [horner]
    | cons a l ih => simp only [List.foldr_cons,horner,eval_add ev,eval_scale ev,eval_shift ev x r rel,ih];ring
  · intro l h
    change l.all op.zeroTest=true at h
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      simp [horner,ev.zero _ h.1,ih h.2]

#print axioms poly_evaluation
end CunninghamChain.QuinticRunge
