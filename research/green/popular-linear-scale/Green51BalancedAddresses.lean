import Green51AddressDirections

/-! # Uniform binary addresses and exact pair counts with spare coordinates -/

open scoped Pointwise

open Finset Green50Downsets Green51TopLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51AddressPopularity

noncomputable def address (s : ℕ) : Cube s ≃ Fin (2^s) :=
  Fintype.equivFinOfCardEq (by simp [Green50Downsets.Cube])

noncomputable def lookup (s t : ℕ) (y : Cube s × Cube t) : Fin (2^s) := address s y.1

theorem lookup_count (s t : ℕ) (S : Finset (Fin (2^s))) :
    (univ.filter fun y : Cube s × Cube t => lookup s t y ∈ S).card = S.card*2^t := by
  have cnt : ∑ z : Cube s, (if address s z ∈ S then 1 else 0 : ℕ) = S.card := by
    calc _ = ∑ i : Fin (2^s), (if i∈S then 1 else 0 : ℕ) :=
             Fintype.sum_equiv (address s) _ _ (fun _ => rfl)
         _ = _ := by simp
  rw [card_filter,Fintype.sum_prod_type,←cnt,sum_mul]
  apply sum_congr rfl
  intro y _
  by_cases h : address s y ∈ S <;> simp [lookup,h,Green50Downsets.Cube]

theorem product_model (s t b : ℕ)
    (H : Submodule F (Cube (2^s) × Cube s × Cube t))
    (high : 2^s+s+t ≤ finrank F H+b) :
    ∃ z ∈ H, 2*(readPairs (lookup s t) z).card ≤ b*2^t*2^(2^s) := by
  apply balanced_pairs (lookup s t) (2^t) (lookup_count s t) H
  simpa [Module.finrank_prod,Green50Downsets.Cube,add_assoc] using high

end Green51AddressPopularity

#print axioms Green51AddressPopularity.address
#print axioms Green51AddressPopularity.lookup
#print axioms Green51AddressPopularity.lookup_count
#print axioms Green51AddressPopularity.product_model
