import Green53SparseCoordinateUniformity
import Mathlib

/-! # Counting binary linear maps with a fixed rank -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles
open scoped Classical

abbrev Hom (n r : ℕ) := Cube n →ₗ[ZMod 2] Cube r

noncomputable instance homFintype (n r : ℕ) : Fintype (Hom n r) :=
  Fintype.ofInjective (fun f : Hom n r => (f : Cube n → Cube r)) DFunLike.coe_injective

theorem map_count (n r : ℕ) : Fintype.card (Hom n r)=2^(r*n) := by
  let e : (Fin n → Cube r) ≃ₗ[ZMod 2] Hom n r := (Pi.basisFun (ZMod 2) (Fin n)).constr (ZMod 2)
  rw [←Fintype.card_congr e.toEquiv]
  simp [Cube,Fintype.card_fun,ZMod.card,pow_mul]

theorem rank_factors {n r j : ℕ} (f : Hom n r) (rank : finrank (ZMod 2) f.range=j) :
    ∃ u : Hom n j,∃ v : Hom j r,f=v.comp u := by
  let e : f.range ≃ₗ[ZMod 2] Cube j :=
    LinearEquiv.ofFinrankEq _ _ (rank.trans (finrank_fin_fun ..).symm)
  exact ⟨e.toLinearMap.comp f.rangeRestrict,
    f.range.subtype.comp e.symm.toLinearMap,LinearMap.ext fun x => by simp⟩

theorem rank_layer_count (n r j : ℕ) :
    (univ.filter (fun f : Hom n r => finrank (ZMod 2) f.range=j)).card≤2^(j*n+r*j) := by
  let prod (p : Hom n j × Hom j r) := p.2.comp p.1
  have cover : Set.SurjOn prod (univ : Finset (Hom n j × Hom j r))
      (univ.filter (fun f : Hom n r => finrank (ZMod 2) f.range=j)) := by
    intro f hf
    obtain ⟨u,v,h⟩ := rank_factors f (mem_filter.mp hf).2
    exact ⟨(u,v),mem_univ _,h.symm⟩
  simpa [Fintype.card_prod,map_count,pow_add] using card_le_card_of_surjOn prod cover

theorem kernel_count {n r : ℕ} (f : Hom n r) :
    Nat.card f.ker=2^(n-finrank (ZMod 2) f.range) := by
  have dim := f.finrank_range_add_finrank_ker
  rw [show finrank (ZMod 2) (Cube n)=n from finrank_fin_fun ..] at dim
  letI := Fintype.ofFinite f.ker
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  congr 1
  omega

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.map_count
#print axioms Green51FixedCodimensionFlats.rank_factors
#print axioms Green51FixedCodimensionFlats.rank_layer_count
#print axioms Green51FixedCodimensionFlats.kernel_count
