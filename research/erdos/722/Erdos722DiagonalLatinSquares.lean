import Erdos722LatinCubeNormalization
import Mathlib.Data.Fin.Init

/-! # Diagonally equivariant Latin cubes and their two-variable difference tables -/
namespace Erdos722.DiagonalPeriods

open LatinFillings

abbrev S := Fin 4
abbrev SquareTable := S → S → S

def Diagonal (q : Table) : Prop :=
  ∀ x y z w, q (x ^^^ w) (y ^^^ w) (z ^^^ w) = q x y z ^^^ w

def fromSquare (f : SquareTable) : Table := fun x y z => x ^^^ f (y ^^^ x) (z ^^^ x)

def difference (f : SquareTable) (x y : S) := f x y ^^^ x ^^^ y

def periods (f : SquareTable) : Finset (S × S) :=
  Finset.univ.filter fun v => ∀ x y, difference f (x ^^^ v.1) (y ^^^ v.2) = difference f x y

private theorem flip (x y : S) : x ^^^ (x ^^^ y) = y := (by decide +kernel : ∀ a b : S, a ^^^ (a ^^^ b) = b) x y
private theorem commute (x y : S) : x ^^^ y = y ^^^ x := Fin.xor_comm ..

theorem recover (q : Table) (h : Diagonal q) : fromSquare (q 0) = q := by
  funext x y z
  have m := h x y z x
  rw [Fin.xor_self] at m
  change x ^^^ q 0 (y ^^^ x) (z ^^^ x) = q x y z
  rw [m,commute (q x y z) x,flip]

theorem diagonal_fromSquare (f : SquareTable) : Diagonal (fromSquare f) := by
  have rect : ∀ x y w : S, (y ^^^ w) ^^^ (x ^^^ w) = y ^^^ x := by decide +kernel
  have rot : ∀ x w t : S, (x ^^^ w) ^^^ t = (x ^^^ t) ^^^ w := by decide +kernel
  intro x y z w
  simp only [fromSquare,rect,rot x w]

/-- On the square, rows, columns and the twisted diagonals give the three Latin axes. -/
def GoodSquare (f : SquareTable) : Prop :=
  (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j)) ∧
  (∀ d, Function.Injective (fun i => i ^^^ f i (i ^^^ d)))

theorem good_of_latin (q : Quasigroup) (h : Diagonal q.val) : GoodSquare (q.val 0) := by
  refine ⟨fun i => q.prop.2.2 0 i,fun j => q.prop.2.1 0 j,?_⟩
  intro d a b eq
  apply q.prop.1 0 d
  have qa := congrFun (congrFun (congrFun (recover q.val h) a) 0) d
  have qb := congrFun (congrFun (congrFun (recover q.val h) b) 0) d
  change q.val a 0 d = q.val b 0 d
  rw [← qa,← qb]
  have zero (i : S) : (0:S) ^^^ i = i := (commute 0 i).trans (Fin.xor_zero _)
  simpa only [fromSquare,zero,commute d a,commute d b] using eq

private theorem left_cancel (x : S) : Function.Injective (fun y : S => x ^^^ y) := by
  intro y z h
  simpa only [flip] using congrArg (fun t => x ^^^ t) h

theorem latin_of_good {f : SquareTable} (h : GoodSquare f) : Latin (fromSquare f) := by
  have perm (y : S) : Function.Injective (fun t : S => t ^^^ y) := by
    simpa only [commute _ y] using left_cancel y
  have rect : ∀ x y z : S, (y ^^^ x) ^^^ (y ^^^ z) = z ^^^ x := by decide +kernel
  have axis : ∀ x y v : S, y ^^^ ((y ^^^ x) ^^^ v) = x ^^^ v := by decide +kernel
  have eval (x y z : S) :
      fromSquare f x y z = y ^^^ ((y ^^^ x) ^^^ f (y ^^^ x) ((y ^^^ x) ^^^ (y ^^^ z))) := by
    rw [rect,axis]; rfl
  refine ⟨?_,?_,?_⟩
  · intro y z a b hab
    change fromSquare f a y z = fromSquare f b y z at hab
    rw [eval a y z,eval b y z] at hab
    exact left_cancel y (h.2.2 (y ^^^ z) (left_cancel y hab))
  · intro x z a b hab
    exact perm x (h.2.1 (z ^^^ x) (left_cancel x hab))
  · intro x y a b hab
    exact perm x (h.1 (y ^^^ x) (left_cancel x hab))

/-- A square and its associated cube furnish inverse parameterizations. -/
theorem square_iff (f : SquareTable) : Latin (fromSquare f) ↔ GoodSquare f := by
  constructor
  · intro h
    have zero (j : S) : (0:S) ^^^ j=j := (commute 0 j).trans (Fin.xor_zero _)
    have at_zero : fromSquare f 0 = f := by
      funext y z
      simp only [fromSquare,Fin.xor_zero,zero]
    exact at_zero ▸ good_of_latin ⟨fromSquare f,h⟩ (diagonal_fromSquare f)
  · exact latin_of_good

#print axioms square_iff
#print axioms recover
#print axioms diagonal_fromSquare
#print axioms good_of_latin
end Erdos722.DiagonalPeriods
