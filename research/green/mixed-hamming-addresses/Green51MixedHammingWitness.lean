import Green51MixedAddressWeights
import Green51StrictMiddleRow

/-! # A mixed addressing input with a small direction on every linear hyperplane -/

open scoped Pointwise

open Finset Green50Downsets Green51TopLayers Green51PopularLayers Green51AddressPopularity Green53ParityThreshold Module
open scoped Classical
namespace Green51MixedHamming

noncomputable def input {n m s K l : ℕ} (dim : n=m+s) (allocation : 2^s=m*K+l) (r : ℕ) : Finset (Cube n) :=
  (table (rows allocation (Green50Sharp.ball m r))).map (Green51UnevenAddresses.chart m s dim).symm.toEquiv.toEmbedding

theorem cardinality {n m s K l r : ℕ} (dim : n=m+s) (allocation : 2^s=m*K+l) (shape : m=2*r+2) :
    2*(input dim allocation r).card+l*m.choose (m/2)=2^n := by
  rw [input,card_map,volume_identity,dim,pow_add,allocation]
  have h := middle_mass shape
  nlinarith only [congrArg (fun x : ℕ => l*x) h]

theorem hyperplane {n m s K l r : ℕ} (dim : n=m+s) (allocation : 2^s=m*K+l) (shape : m=2*r+2)
    (H : Submodule F (Cube n)) (high : n≤finrank F H+1) :
    ∃ z∈H, 2*(representatives (input dim allocation r) z).card ≤ K*2^m := by
  let e := Green51UnevenAddresses.chart m s dim
  let B := table (rows allocation (Green50Sharp.ball m r))
  let H' := H.map e.toLinearMap
  have rank : finrank F H'=finrank F H := (H.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  obtain ⟨v,hv,small⟩ := high_direction (Y:=Cube s) H' (b:=1) (by simpa [Green50Downsets.Cube,←dim,rank] using high)
  obtain ⟨z,hz,eq⟩ := hv
  have veq : e.symm (v,0)=z := by rw [←eq]; exact e.symm_apply_apply z
  refine ⟨z,hz,?_⟩
  have trans : representatives (input dim allocation r) z =
      (B.filter fun p => (v,0)+p∈B).map e.symm.toEquiv.toEmbedding := by
    rw [←veq]
    ext a
    obtain ⟨x,rfl⟩ := e.symm.surjective a
    change e.symm x ∈ representatives (B.map e.symm.toEquiv.toEmbedding) (e.symm (v,0)) ↔ _
    simp [representatives,←map_add]
  rw [trans,card_map]
  change 2*((table _).filter _).card≤_
  rw [pair_identity allocation _ v (middle_absent shape v small)]
  simpa using Nat.mul_le_mul_right (2^m) (Nat.mul_le_mul_right K small)

theorem finite_obstruction {n m s K l r : ℕ} (dim : n=m+s) (allocation : 2^s=m*K+l) (shape : m=2*r+2)
    (capacity : n*K≤2^s) :
    ∃ A : Finset (Cube n), 2*A.card+l*m.choose (m/2)=2^n ∧
      ∀ H : Submodule F (Cube n), n≤finrank F H+1 →
        ∃ z∈H, 2*n*(representatives A z).card≤2^n := by
  refine ⟨_,cardinality dim allocation shape,fun H high => ?_⟩
  obtain ⟨z,hz,h⟩ := hyperplane dim allocation shape H high
  refine ⟨z,hz,?_⟩
  calc
    _ = n*(2*(representatives _ z).card) := by ring
    _ ≤ n*(K*2^m) := Nat.mul_le_mul_left n h
    _ ≤ 2^n := by rw [dim,pow_add] at *; nlinarith only [Nat.mul_le_mul_right (2^m) capacity]

end Green51MixedHamming

#print axioms Green51MixedHamming.input
#print axioms Green51MixedHamming.cardinality
#print axioms Green51MixedHamming.hyperplane
#print axioms Green51MixedHamming.finite_obstruction
