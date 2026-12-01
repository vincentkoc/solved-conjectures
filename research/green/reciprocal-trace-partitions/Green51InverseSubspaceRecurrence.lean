import Mathlib

/-! # Reciprocal sums over binary affine subspaces -/

open scoped Pointwise

open Finset

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2]

def subspaceMap : (s : ℕ) → (Fin s → K) → K → K
  | 0,_,x => x
  | s+1,h,x =>
    let L := subspaceMap s (Fin.tail h)
    L x*(L x+L (h 0))

def numerator : (s : ℕ) → (Fin s → K) → K
  | 0,_ => 1
  | s+1,h => numerator s (Fin.tail h)*subspaceMap s (Fin.tail h) (h 0)

def cubeSum (f : K → K) : (s : ℕ) → (Fin s → K) → K → K
  | 0,_,x => f x
  | s+1,h,x => cubeSum f s (Fin.tail h) x+cubeSum f s (Fin.tail h) (x+h 0)

theorem map_additive (s : ℕ) (h : Fin s → K) (x y : K) :
    subspaceMap s h (x+y)=subspaceMap s h x+subspaceMap s h y := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [subspaceMap,ih]
    ring_nf <;> reduce_mod_char!

theorem map_at_zero (s : ℕ) (h : Fin s → K) : subspaceMap s h 0=0 := by
  have eq := map_additive s h 0 0
  rw [zero_add,CharTwo.add_self_eq_zero] at eq
  exact eq

theorem reciprocal_off_kernel (s : ℕ) (h : Fin s → K) (x : K) (nz : subspaceMap s h x≠0) :
    cubeSum (fun y : K => y⁻¹) s h x=numerator s h/subspaceMap s h x := by
  induction s generalizing x with
  | zero => simp [cubeSum,numerator,subspaceMap,one_div]
  | succ s ih =>
    let L := subspaceMap s (Fin.tail h)
    let C := numerator s (Fin.tail h)
    change L x*(L x+L (h 0))≠0 at nz
    have hx := left_ne_zero_of_mul nz
    have hn := right_ne_zero_of_mul nz
    have add : L (x+h 0) = L x+L (h 0) := map_additive _ _ _ _
    have hy : L (x+h 0)≠0 := add ▸ hn
    change cubeSum _ s _ x+cubeSum _ s _ (x+h 0)=C*L (h 0)/(L x*(L x+L (h 0)))
    rw [ih _ _ hx,ih _ _ hy]
    change C/L x+C/L (x+h 0)=_
    rw [add]
    field_simp [hx,hn]
    <;> ring_nf <;> reduce_mod_char!

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.map_additive
#print axioms Green51ReciprocalCubes.map_at_zero
#print axioms Green51ReciprocalCubes.reciprocal_off_kernel
