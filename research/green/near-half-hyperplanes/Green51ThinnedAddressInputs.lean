import Green51ThinnedAddressProducts

/-! # Thinned address sets in the literal binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green51PopularLayers Green51TopLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51ThinnedAddresses

def dimension (s : ℕ) := 2^s+1+s

noncomputable def input (s k : ℕ) : Finset (Cube (dimension s)) :=
  (product s k).map (Green51UnevenAddresses.chart (2^s+1) s rfl).symm.toEquiv.toEmbedding

theorem volume (s k : ℕ) (cap : 4*k≤2^(2^s+1)) :
    4*(input s k).card=2^(dimension s)+4*2^s*k := by
  simp only [input,dimension,card_map]
  rw [product_card s k cap,pow_add (2:ℕ) (2^s+1) s]
  ring

theorem witness (s k : ℕ) (H : Submodule F (Cube (dimension s)))
    (high : dimension s≤finrank F H+1) : ∃ z∈H, (representatives (input s k) z).card≤2*k := by
  let e := Green51UnevenAddresses.chart (2^s+1) s (n:=dimension s) rfl
  let H' := H.map e.toLinearMap
  have rank : finrank F H'=finrank F H := (H.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  obtain ⟨v,hv,small⟩ := high_direction (Y:=Cube s) H' (b:=1) (by simpa [Green50Downsets.Cube,rank,dimension] using high)
  obtain ⟨z,hz,eq⟩ := hv
  have veq : e.symm (v,0)=z := by rw [←eq]; exact e.symm_apply_apply z
  refine ⟨z,hz,?_⟩
  have trans : representatives (input s k) z = ((product s k).filter fun p => (v,0)+p∈product s k).map e.symm.toEquiv.toEmbedding := by
    rw [←veq]
    ext a
    obtain ⟨x,rfl⟩ := e.symm.surjective a
    change e.symm x ∈ representatives ((product s k).map e.symm.toEquiv.toEmbedding) (e.symm (v,0)) ↔ _
    simp [representatives,←map_add]
  rw [trans,card_map]
  exact direction_bound s k v small

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.dimension
#print axioms Green51ThinnedAddresses.input
#print axioms Green51ThinnedAddresses.volume
#print axioms Green51ThinnedAddresses.witness
