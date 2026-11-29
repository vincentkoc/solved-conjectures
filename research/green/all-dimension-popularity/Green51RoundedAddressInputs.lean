import Green51RoundedAddressFibres
import Green51ShellEditReserve

/-! # A half-density address input in every dimension with a finite representation bound -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green51PopularLayers Green51TopLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51UnevenAddresses

noncomputable def chart {n : ℕ} (m s : ℕ) (size : n=m+s) : Cube n ≃ₗ[F] Cube m × Cube s :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    simpa [Module.finrank_prod,Green50Downsets.Cube] using size))

noncomputable def input {n : ℕ} (m s : ℕ) (size : n=m+s) (hm : 0 < m) : Finset (Cube n) :=
  (readSet (selector s m hm)).map (chart m s size).symm.toEquiv.toEmbedding

theorem half_input {n : ℕ} (m s : ℕ) (size : n=m+s) (hm : 0 < m) :
    2*(input m s size hm).card=2^n := by
  rw [input,card_map,volume,size]; simp [Green50Downsets.Cube,pow_add,mul_comm]

theorem rounded_witness {n : ℕ} (m s : ℕ) (size : n=m+s) (hm : 0 < m)
    (H : Submodule F (Cube n)) {b : ℕ} (high : n≤finrank F H+b) :
    ∃ z∈H, 2*(representatives (input m s size hm) z).card ≤ b*slots (2^s) m*2^m := by
  let e := chart m s size
  let g := selector s m hm
  let H' := H.map e.toLinearMap
  have rank : finrank F H'=finrank F H := (H.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  obtain ⟨v,hv,zv⟩ := high_direction (Y:=Cube s) H' (b:=b) (by simpa [Green50Downsets.Cube,←size,rank] using high)
  obtain ⟨z,hz,eq⟩ := hv
  have veq : e.symm (v,0)=z := by rw [←eq]; exact e.symm_apply_apply z
  refine ⟨z,hz,?_⟩
  have trans : representatives (input m s size hm) z = (readPairs g (v,0)).map e.symm.toEquiv.toEmbedding := by
    rw [←veq]
    ext a
    obtain ⟨x,rfl⟩ := e.symm.surjective a
    change e.symm x ∈ representatives ((readSet g).map e.symm.toEquiv.toEmbedding) (e.symm (v,0)) ↔ _
    simp [representatives,readPairs,←map_add]
  rw [trans,card_map,pairs]
  have lookup : (univ.filter fun y : Cube s => v (g y)=0) = univ.filter fun y => selector s m hm y∈zeros v := by
    ext y; simp [g,zeros]
  rw [lookup]
  exact Nat.mul_le_mul_right _ ((balanced s m hm (zeros v)).trans (Nat.mul_le_mul_right _ zv))

end Green51UnevenAddresses

#print axioms Green51UnevenAddresses.chart
#print axioms Green51UnevenAddresses.input
#print axioms Green51UnevenAddresses.half_input
#print axioms Green51UnevenAddresses.rounded_witness
