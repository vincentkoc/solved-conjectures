import Green51ShortShearBudgets
import Green50BCH

/-! # Shortening binary BCH columns to a prescribed shear library -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShortErasureBudgets Green51ShearErasureCodes
open scoped Classical BigOperators

namespace Green51FixedErasureRedundancy

theorem odd_power_syndromes {K : Type*} [Field K] [CharP K 2] {n r : ℕ} (u : Fin n → Kˣ)
    (inj : Function.Injective u) : detects (fun j => Green50BCH.column r (u j:K)) (2*r) := by
  classical
  intro D non small
  let e := D.equivFin.symm
  let w : Fin D.card → K := fun i => (u (e i).val:K)
  have faith : Function.Injective w := Units.val_injective.comp (inj.comp (Subtype.val_injective.comp e.injective))
  have neq := Green50BCH.column_girth (n:=D.card) (t:=r) (card_pos.mpr non) small w faith (fun i => (u (e i).val).ne_zero)
  have eq : (∑ i : Fin D.card,Green50BCH.column r (w i))=∑ j∈D,Green50BCH.column r (u j:K) := by
    change (∑ i : Fin D.card,(fun j : D => Green50BCH.column r (u j.val:K)) (e i))=_
    exact (e.sum_comp (fun j : D => Green50BCH.column r (u j.val:K))).trans (Finset.sum_coe_sort D (fun i => Green50BCH.column r (u i:K)))
  rwa [eq] at neq

theorem bch_checks {n r m : ℕ} (hm : 0 < m) (length : n+1≤2^m) :
    ∃ H : Fin n → Bits (r*m), detects H (2*r) := by
  classical
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite _
  have card : Fintype.card K=2^m := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 m hm.ne'
  have size : Fintype.card (Fin n)≤Fintype.card Kˣ := by rw [Fintype.card_fin,Fintype.card_units,card];omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le size
  let e : (Fin r → K) ≃ₗ[F] Bits (r*m) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype,Module.finrank_pi,Fintype.card_fin];simp [K,GaloisField.finrank _ hm.ne'])
  refine ⟨fun j => e (Green50BCH.column r (u j:K)),?_⟩
  intro D non small eq
  apply odd_power_syndromes (r:=r) u u.injective D non small
  apply e.injective
  simpa [map_sum] using eq

theorem bch_upper {n s r m : ℕ} (hm : 0 < m) (length : n+1≤2^m) (room : s+r*m≤n) :
    feasible n s (2*r) := by
  obtain ⟨H,good⟩ := bch_checks (r:=r) hm length
  exact generators_of_checks H good room

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.odd_power_syndromes
#print axioms Green51FixedErasureRedundancy.bch_checks
#print axioms Green51FixedErasureRedundancy.bch_upper
