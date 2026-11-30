import Green51PairMaskInventory
import Green51CosetFunctionSamples

/-! # Multiplying the joint representation inventories of binary cosets -/

open scoped Pointwise

open Finset Green51GraphDoubleCovariance
namespace Green51UniformSliceSpectrum
open scoped Classical
local notation "F" => ZMod 2
local notation "Z" => F×F

theorem mask_generating_function {X R : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X] [Module F X]
    [CommSemiring R] {a b : X} (ha : a≠0) (hb : b≠0) (ne : a≠b) (z u v : R) :
    (∑ f : X→Bool, z^(mask_size f)*u^(mask_reps f a)*v^(mask_reps f b))=
      (inventory z u v)^(Fintype.card X/4) := by
  classical
  obtain ⟨K,e,ea,eb⟩ := square_chart ha hb ne
  let E := Green51RectangularGraphFlats.restrict_cube (Y:=Bool) e.toEquiv
  have step (i : K) (x h : Z) : e (i,x+h)=e (i,x)+e (0,h) := by rw [←map_add];simp
  have split (q : X→ℕ) : ∑ x, q x=∑ i : K, ∑ y : Z, q (e (i,y)) := by
    calc _ = ∑ p : K×Z, q (e p) := (Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)).symm
         _ = _ := Fintype.sum_prod_type _
  have size (f : X→Bool) : mask_size f=∑ i, mask_size (E f i) :=
    split (fun x => (f x).toNat)
  have reps (f : X→Bool) (h : Z) : mask_reps f (e (0,h))=∑ i, mask_reps (E f i) h := by
    simpa only [mask_reps,E,Green51RectangularGraphFlats.restrict_cube,Equiv.coe_fn_mk,
      LinearEquiv.coe_toEquiv,step] using split (fun x => (f x).toNat*(f (x+e (0,h))).toNat)
  have sz : Fintype.card K*4=Fintype.card X := by
    simpa [Fintype.card_prod] using Fintype.card_congr e.toEquiv
  have exp : Fintype.card X/4=Fintype.card K := by omega
  let w (f : Z→Bool) := z^(mask_size f)*u^(mask_reps f (1,0))*v^(mask_reps f (0,1))
  calc _ = ∑ g : K→Z→Bool, ∏ i, w (g i) := by
              apply Fintype.sum_equiv E
              intro f
              rw [size,←ea,←eb,reps,reps]
              simp [w,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
       _ = ∏ _i : K, (∑ f, w f) := by rw [Fintype.prod_sum]
       _ = _ := by simp [w,mask_square_inventory,exp]

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.mask_generating_function
