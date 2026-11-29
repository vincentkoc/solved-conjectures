import Erdos722AffineBlockRestriction
import Erdos722SimpleCharacterCount

/-! # A monochromatic character is one point evaluation or a difference of two -/
namespace Erdos722.IndexTwoMotions
open Finset FourPoint MaximalMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def evalAt (x : Cube d) : Datum d →+ Fibre where
  toFun v := interpolate v x
  map_zero' := by simp [interpolate]
  map_add' _ _ := by simp [interpolate,smul_add,sum_add_distrib]

def pairAt (x : Cube d) (extra : Bool) : Datum d →+ Fibre :=
  evalAt x + if extra then evalAt 0 else 0

def dotHom (c : Fibre) : Fibre →+ ZMod 2 where
  toFun := dot c
  map_zero' := by simp [dot]
  map_add' _ _ := by simp [dot,mul_add]; abel

theorem eval_axis (x : Cube d) (i : Option (Fin d)) (w : Fibre) :
    evalAt x (Pi.single i w)=bit i x • w := by
  change (∑ k,bit k x • Pi.single (M:=fun _ => Fibre) i w k)=_
  rw [sum_eq_single i]
  · simp
  · intro k _ h;simp [Pi.single,Function.update_of_ne h]
  · simp

/-- The origin can correct the constant coefficient without changing any of
the other barycentric coefficients. Thus both parity classes occur. -/
theorem mono_pair (c : Fibre) (S : Finset (Option (Fin d))) :
    ∃ x : Cube d,∃ extra : Bool,form (monoMask c S)=(dotHom c).comp (pairAt x extra) := by
  let x : Cube d := fun j => if some j∈S then 1 else 0
  let target : ZMod 2 := if none∈S then 1 else 0
  let extra := decide (bit none x ≠ target)
  refine ⟨x,extra,?_⟩
  let L := (dotHom c).comp (pairAt x extra)
  have unary (i : Option (Fin d)) (w : Fibre) :
      L (Pi.single i w)=dot (monoMask c S i) w := by
    change dot c (evalAt x (Pi.single i w)+(if extra then evalAt 0 else 0) (Pi.single i w))=_
    cases i with
    | some j =>
      by_cases h : some j∈S <;> cases extra <;>
        simp [eval_axis,bit,x,h,monoMask,dot]
    | none =>
      rcases (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) (bit none x) with e|e <;>
        by_cases h : none∈S <;>
        simp [extra,target,e,h,eval_axis,show bit (d:=d) none 0=1 by simp [bit],monoMask,dot,fibre_double]
  change form (monoMask c S)=L
  rw [←form_mask L]
  congr 1
  funext i
  exact Prod.ext (by simp [mask,unary,dot]) (by simp [mask,unary,dot])

#print axioms eval_axis
#print axioms mono_pair
end
end Erdos722.IndexTwoMotions
