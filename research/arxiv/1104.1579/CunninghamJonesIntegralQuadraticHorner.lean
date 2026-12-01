import Mathlib

/-! Traces and congruences for integer polynomials at an imaginary quadratic root. -/
namespace CunninghamChain.JonesQuadraticTrace

def value {R : Type*} [CommRing R] (z : R) : List ℤ → R
  | [] => 0
  | a :: l => (a : R) + z * value z l

def pair {R : Type*} [CommRing R] (s b : R) : List ℤ → R × R
  | [] => (0, 0)
  | a :: l => let v := pair s b l; ((a : R) - b*v.2, v.1+s*v.2)

theorem value_pair {R : Type*} [CommRing R] (s b : ℤ) (z : R)
    (root : z^2=(s:R)*z-(b:R)) (l : List ℤ) :
    value z l = ((pair s b l).1 : R) + ((pair s b l).2 : R)*z := by
  induction l with
  | nil => simp [value,pair]
  | cons a l ih =>
    simp only [value, pair, Int.cast_sub, Int.cast_mul, Int.cast_add, ih]
    linear_combination ((pair s b l).2 : R)*root

theorem map_pair {R : Type*} [CommRing R] (s b : ℤ) (l : List ℤ) :
    pair (s:R) (b:R) l = (((pair s b l).1 : R), ((pair s b l).2 : R)) := by
  induction l with
  | nil => simp [pair]
  | cons a l ih => simp [pair,ih]

theorem first_zero {R : Type*} [CommRing R] (s : R) (l : List ℤ) :
    (pair s 0 l).1 = (l.headD 0 : R) := by cases l <;> simp [pair]

theorem zero_eval {R : Type*} [CommRing R] (s : R) (l : List ℤ) :
    (pair s 0 l).1 + s*(pair s 0 l).2 = value s l := by
  induction l with
  | nil => simp [pair,value]
  | cons a l ih => simp [pair,value,ih]

def trace (s b : ℤ) (l : List ℤ) : ℤ :=
  2*(pair s b l).1+s*(pair s b l).2

theorem trace_re {s b : ℤ} {z : ℂ} (root : z^2=(s:ℂ)*z-b)
    (realPart : (s:ℝ)=2*z.re) (l : List ℤ) :
    (trace s b l : ℝ)=2*(value z l).re := by
  rw [value_pair s b z root]
  simp [trace,Complex.add_re,Complex.mul_re,realPart]
  ring

theorem trace_mod {R : Type*} [CommRing R] (s b : ℤ) (zero : (b:R)=0) (l : List ℤ) :
    (trace s b l : R) = (l.headD 0 : R)+value (s:R) l := by
  have e:=map_pair (R:=R) s b l
  rw [zero] at e
  have a:=congrArg Prod.fst e
  have d:=congrArg Prod.snd e
  dsimp only at a d
  rw [←zero_eval (s:R) l,←first_zero (s:R) l]
  unfold trace
  push_cast
  rw [←a,←d]
  ring


theorem zero_linear {R : Type*} [CommRing R] (s b : ℤ) (zero : (b:R)=0) (l : List ℤ) :
    ((pair s b (0::l)).2 : R) = value (s:R) l := by
  have e:=map_pair (R:=R) s b (0::l)
  rw [zero] at e
  have h:=congrArg Prod.snd e
  change (pair (s:R) 0 l).1+(s:R)*(pair (s:R) 0 l).2 = _ at h
  exact h.symm.trans (zero_eval _ _)

#print axioms trace_mod
end CunninghamChain.JonesQuadraticTrace
