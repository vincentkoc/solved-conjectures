import Green51SquareEdgeColors
import Mathlib.Algebra.MonoidAlgebra.Defs

/-! # An inventory of binary four-point cells by size and ordered representations -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceSpectrum
open scoped Classical
local notation "F" => ZMod 2
local notation "Z" => F×F

def mask_size {V : Type*} [Fintype V] (f : V→Bool) : ℕ := ∑ x, (f x).toNat

def mask_reps {V : Type*} [Fintype V] [Add V] (f : V→Bool) (a : V) : ℕ :=
  ∑ x, (f x).toNat * (f (x+a)).toNat

def inventory {R : Type*} [CommSemiring R] (z u v : R) : R :=
  1+4*z+(2+2*u^2+2*v^2)*z^2+4*u^2*v^2*z^3+u^4*v^4*z^4

private theorem sum_binary {R : Type*} [AddCommMonoid R] (f : F→R) :
    ∑ x, f x=f 0+f 1 := by
  rw [show (univ : Finset F)={0,1} by decide, sum_pair (by decide : (0:F)≠1)]

theorem square_inventory {R : Type*} [CommSemiring R] (z u v : R) :
    (∑ p : (Bool×Bool)×(Bool×Bool),
      let a:=p.1.1.toNat
      let b:=p.1.2.toNat
      let c:=p.2.1.toNat
      let d:=p.2.2.toNat
      z^(a+b+c+d)*u^(2*(a*c+b*d))*v^(2*(a*d+b*c)))=inventory z u v := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [inventory, Bool.toNat] <;> ring

theorem mask_square_inventory {R : Type*} [CommSemiring R] (z u v : R) :
    (∑ f : Z→Bool, z^(mask_size f)*u^(mask_reps f (1,0))*v^(mask_reps f (0,1)))=
      inventory z u v := by
  let e := (Green51GraphDoubleCovariance.corners (Y:=Bool)).trans
    (Equiv.sigmaEquivProd (Bool×Bool) (Bool×Bool))
  rw [←square_inventory]
  apply Fintype.sum_equiv e
  intro f
  have two : (1:F)+1=0 := rfl
  simp [mask_size,mask_reps,Fintype.sum_prod_type,sum_binary,e,
    Green51GraphDoubleCovariance.corners,Prod.mk_add_mk,two]
  ring_nf

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.mask_size
#print axioms Green51UniformSliceSpectrum.mask_reps
#print axioms Green51UniformSliceSpectrum.inventory
#print axioms Green51UniformSliceSpectrum.square_inventory
#print axioms Green51UniformSliceSpectrum.mask_square_inventory
