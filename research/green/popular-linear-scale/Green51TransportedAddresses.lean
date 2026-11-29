import Green51BalancedAddresses
import Green51ShellEditReserve

/-! # Transporting a balanced address input to the literal binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51AddressPopularity

noncomputable def chart {n : ℕ} (s t : ℕ) (size : n=2^s+s+t) :
    Cube n ≃ₗ[F] (Cube (2^s) × Cube s × Cube t) :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    simpa [Module.finrank_prod,Green50Downsets.Cube,add_assoc] using size))

noncomputable def input {n : ℕ} (s t : ℕ) (size : n=2^s+s+t) : Finset (Cube n) :=
  (readSet (lookup s t)).map (chart s t size).symm.toEquiv.toEmbedding

theorem input_card {n : ℕ} (s t : ℕ) (size : n=2^s+s+t) :
    2*(input s t size).card = 2^n := by
  rw [input,card_map,volume,size]
  simp [Green50Downsets.Cube,pow_add]
  ring

theorem pair_transport {n : ℕ} (s t : ℕ) (size : n=2^s+s+t) (w : Cube (2^s) × Cube s × Cube t) :
    (representatives (input s t size) ((chart s t size).symm w)).card = (readPairs (lookup s t) w).card := by
  let e := chart s t size
  have eq : representatives (input s t size) (e.symm w) =
      (readPairs (lookup s t) w).map e.symm.toEquiv.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.symm.surjective v
    change e.symm z ∈ (representatives ((readSet (lookup s t)).map e.symm.toEquiv.toEmbedding) (e.symm w)) ↔ _
    simp [representatives,readPairs,←map_add]
  rw [eq,card_map]

theorem witness {n : ℕ} (s t : ℕ) (size : n=2^s+s+t)
    (H : Submodule F (Cube n)) {b : ℕ} (high : n ≤ finrank F H+b) :
    ∃ z ∈ H, 2*(2^s)*(representatives (input s t size) z).card ≤ b*2^n := by
  let e := chart s t size
  let H' := H.map e.toLinearMap
  have rank : finrank F H' = finrank F H := (H.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  obtain ⟨w,hw,small⟩ := product_model s t b H' (by simpa [←size,rank] using high)
  obtain ⟨v,hv,eq⟩ := hw
  have veq : e.symm w = v := by rw [←eq]; exact e.symm_apply_apply _
  refine ⟨v,hv,?_⟩
  have transported : (representatives (input s t size) v).card = (readPairs (lookup s t) w).card := by
    rw [←veq]; exact pair_transport s t size w
  rw [transported,size,pow_add,pow_add]
  have hh := Nat.mul_le_mul_left (2^s) small
  nlinarith only [hh]

end Green51AddressPopularity

#print axioms Green51AddressPopularity.chart
#print axioms Green51AddressPopularity.input
#print axioms Green51AddressPopularity.input_card
#print axioms Green51AddressPopularity.pair_transport
#print axioms Green51AddressPopularity.witness
