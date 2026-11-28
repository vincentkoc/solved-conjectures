import Erdos722LatinShiftSeparation
import Mathlib.Data.Fin.Init
/-! # Affine permutations on four symbols -/
namespace Erdos722.FourSymbolTranslations
abbrev S := Fin 4

set_option maxHeartbeats 4000000 in
private theorem four_maps : ∀ f : S → S, (∀ a b, f a = f b → a = b) →
    ∀ x t, f (x ^^^ t) = f x ^^^ (f t ^^^ f 0) := by decide +kernel

theorem perm_xor (f : Equiv.Perm S) (x t : S) :
    f (x ^^^ t) = f x ^^^ (f t ^^^ f 0) :=
  four_maps f (fun _ _ h => f.injective h) x t

private theorem cancel (x t : S) : (x ^^^ t) ^^^ t = x := by
  exact (by decide +kernel : ∀ x t : S, (x ^^^ t) ^^^ t=x) x t

def xorPerm (t : S) : Equiv.Perm S where
  toFun x := x ^^^ t
  invFun x := x ^^^ t
  left_inv x := cancel x t
  right_inv x := cancel x t

def directions (f : Equiv.Perm S) : Equiv.Perm S := f.trans (xorPerm (f 0))

theorem directions_zero (f : Equiv.Perm S) : directions f 0 = 0 := Fin.xor_self _

theorem conjugate_shift (f : Equiv.Perm S) (x t : S) :
    f (xorPerm t x) = xorPerm (directions f t) (f x) := perm_xor f x t

/-- Independent symbol changes can carry any nonzero shift to any other. -/
theorem transitive_nonzero {u v : S} (hu : u≠0) (hv : v≠0) :
    ∃ f : Equiv.Perm S, directions f u=v := by
  let f := Equiv.swap u v
  have fix : f 0=0 := Equiv.swap_apply_of_ne_of_ne hu.symm hv.symm
  refine ⟨f,?_⟩
  change f u ^^^ f 0=v
  rw [fix,Fin.xor_zero]
  exact Equiv.swap_apply_left ..

#print axioms transitive_nonzero
#print axioms perm_xor
#print axioms xorPerm
#print axioms directions
#print axioms directions_zero
#print axioms conjugate_shift

open Equiv Erdos722.FourPoint Erdos722.LatinFillings

/-- Explicit bit coordinates on the four-point fibre. -/
def bitCoordinates : Fibre ≃ S := finProdFinEquiv

private theorem bit_add (x t : Fibre) : bitCoordinates (x+t)=bitCoordinates x ^^^ bitCoordinates t := by
  exact (by decide +kernel : ∀ x t : Fibre, bitCoordinates (x+t)=bitCoordinates x ^^^ bitCoordinates t) x t

/-- Directions in the notebook's symbol labelling. This map fixes the zero direction
even when the chosen symbol bijection sends the fibre origin to a nonzero symbol. -/
noncomputable def symbolDirection : Fibre ≃ S :=
  bitCoordinates.trans (directions (bitCoordinates.symm.trans symbols))

theorem symbol_direction_zero : symbolDirection 0=0 := by
  change directions (bitCoordinates.symm.trans symbols) (bitCoordinates 0)=0
  rw [show bitCoordinates 0=0 by decide +kernel, directions_zero]

theorem symbols_add (x t : Fibre) : symbols (x+t)=symbols x ^^^ symbolDirection t := by
  let f := bitCoordinates.symm.trans symbols
  have convert (u : Fibre) : f (bitCoordinates u)=symbols u := by simp [f]
  calc
    _=f (bitCoordinates (x+t)) := (convert _).symm
    _=f (bitCoordinates x) ^^^ symbolDirection t := by rw [bit_add];exact perm_xor f _ _
    _=_ := by rw [convert]

#print axioms bitCoordinates
#print axioms symbolDirection
#print axioms symbol_direction_zero
#print axioms symbols_add

end Erdos722.FourSymbolTranslations
