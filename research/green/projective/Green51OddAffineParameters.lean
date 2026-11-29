import Green51AffinePlanes

/-! # Parametrizing the odd slice of a four-dimensional binary space -/

namespace Green51AffineRows
open Finset
abbrev Bit := ZMod 2
abbrev Bits := Fin 3 → Bit
def bits (r:Row) : Bits := fun i => if r.val.testBit i.val then 1 else 0

theorem bits_onto : ∀ x:Bits,∃ r,bits r=x := by decide +kernel

theorem mask_table : ∀ (base:Bit) (a:Bits),∃ c:Col,∀ r:Row,
    hit c r=decide (base+∑ i,bits r i*a i=1) := by decide +kernel

theorem plane_of_linear (base:Bit) (f:Bits →ₗ[Bit] Bit) :
    ∃ c:Col,∀ r:Row,hit c r=decide (base+f (bits r)=1) := by
  obtain ⟨c,hit⟩ := mask_table base (fun i => f (Pi.single i 1))
  refine ⟨c,fun r => ?_⟩
  have parts : (∑ i:Fin 3,bits r i • (Pi.single i (1:Bit):Bits))=bits r := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have val := congrArg f parts
  simp only [map_sum,map_smul,smul_eq_mul] at val
  simpa [←val] using hit r

theorem cubic_surjection (V:Type*) [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    (dim:Module.finrank Bit V≤3) : ∃ f:Bits →ₗ[Bit] V,Function.Surjective f := by
  classical
  let b := Module.finBasis Bit V
  let inc : Fin (Module.finrank Bit V) ↪ Fin 3 := Fin.castLEEmb dim
  let restrict : Bits →ₗ[Bit] (Fin (Module.finrank Bit V) → Bit) :=
    LinearMap.pi (fun i => (LinearMap.proj (inc i):Bits →ₗ[Bit] Bit))
  refine ⟨b.equivFun.symm.toLinearMap.comp restrict,fun v => ?_⟩
  let x : Bits := Function.extend inc (b.equivFun v) 0
  have res : restrict x=b.equivFun v := funext (fun i => inc.injective.extend_apply _ _ i)
  exact ⟨x,by change b.equivFun.symm (restrict x)=v;rw [res,b.equivFun.symm_apply_apply]⟩

theorem affine_slice {V:Type*} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    (d:Module.finrank Bit V≤4) (parity:V →ₗ[Bit] Bit) (u:V) (unit:parity u=1) :
    ∃ lift:Bits →ₗ[Bit] V, (∀ x,parity (u+lift x)=1) ∧
      ∀ v,parity v=1 → ∃ r:Row,u+lift (bits r)=v := by
  classical
  have onto : Function.Surjective parity := by
    intro x
    rcases (show ∀ a:Bit,a=0 ∨ a=1 by decide) x with rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨u,unit⟩
  have rank := parity.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self] at rank
  obtain ⟨f,surject⟩ := cubic_surjection parity.ker (by omega)
  refine ⟨parity.ker.subtype.comp f,fun x => ?_,fun v hv => ?_⟩
  · change parity (u+((f x:parity.ker):V))=1
    rw [map_add,unit,show parity (f x)=0 from (f x).property,add_zero]
  · have mem : v-u∈parity.ker := by change parity (v-u)=0;rw [map_sub,hv,unit,sub_self]
    obtain ⟨x,hx⟩ := surject ⟨v-u,mem⟩
    obtain ⟨r,hr⟩ := bits_onto x
    exact ⟨r,by change u+((f (bits r):parity.ker):V)=v;rw [hr,hx];simp⟩
end Green51AffineRows

#print axioms Green51AffineRows.Bit
#print axioms Green51AffineRows.Bits
#print axioms Green51AffineRows.bits
#print axioms Green51AffineRows.bits_onto
#print axioms Green51AffineRows.mask_table
#print axioms Green51AffineRows.plane_of_linear
#print axioms Green51AffineRows.cubic_surjection
#print axioms Green51AffineRows.affine_slice
