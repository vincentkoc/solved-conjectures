import Green40SyndromeColumnLift

/-! # Concatenating covering columns in the binary length problem -/

open Finset Green40 Green40RadiusTwoBall Green40OptimalRedundancy Green40SyndromeColumnLift
open scoped Classical

namespace Green40RedundancyLift

private theorem sum_units {N : ℕ} (S : Finset (Fin N)) :
    ∑ i ∈ S, (Pi.basisFun (ZMod 2) (Fin N)) i = bits S := by
  classical
  ext j
  by_cases hj : j ∈ S <;> simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply,bits,hj]

theorem quotient_columns {N R : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N))
    (h : IsCoveringSubspace N R V) :
    Covers R (fun i => V.mkQ ((Pi.basisFun (ZMod 2) (Fin N)) i)) := by
  intro z
  obtain ⟨b,hb,eq⟩ := quotient_covered V h z
  refine ⟨support b,hb,?_⟩
  rw [←map_sum,sum_units,bits_support,eq]

theorem admits_of_columns {W I : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype I]
    {d R : ℕ} (c : I → W) (cov : Covers R c) (hw : Nat.card W = 2^d) :
    Admits R (Fintype.card I) d := by
  classical
  let N := Fintype.card I
  let e : I ≃ Fin N := Fintype.equivFin _
  let B := Pi.basisFun (ZMod 2) (Fin N)
  let M := B.constr (ZMod 2) (c ∘ e.symm)
  apply kernel_admits M hw
  intro z
  obtain ⟨S,hS,hz⟩ := cov z
  let U := S.map e.toEmbedding
  refine ⟨bits U,show (support _).card ≤ R by simpa [U] using hS,?_⟩
  rw [←sum_units,map_sum]
  change (∑ i ∈ U, B.constr (ZMod 2) (c ∘ e.symm) (B i)) = _
  simpa [U] using hz

theorem drop_zero_columns {I A : Type*} [AddCommMonoid A] {R : ℕ} {c : I → A}
    (h : Covers R c) (p : I → Prop) (hz : ∀ i, ¬p i → c i = 0) :
    Covers R (fun i : Subtype p => c i.val) := by
  classical
  intro z
  obtain ⟨S,hs,eq⟩ := h z
  let e := Function.Embedding.subtype p
  refine ⟨S.subtype p, ?_, ?_⟩
  · rw [←Finset.card_map (f:=e),Finset.subtype_map]
    exact (Finset.card_filter_le ..).trans hs
  · change (∑ i ∈ S.subtype p, c (e i)) = z
    rw [←Finset.sum_map,Finset.subtype_map,←eq]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    exact hz i (fun hp => hn (Finset.mem_filter.mpr ⟨hi,hp⟩))

/-- A radius-R binary code at redundancy d yields one at redundancy d+Rm.
Removing the R zero columns gives the QM1 length when the field has room for all tags. -/
theorem lift_admits {N R d m : ℕ} (H : Admits R N d) (hm : 0 < m) (room : N+R ≤ 2^m) :
    Admits R ((N+R)*2^m-R) (d+R*m) := by
  classical
  obtain ⟨V,cov,ord⟩ := H
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have size : Nat.card K = 2^m := GaloisField.card 2 m hm.ne'
  have fsize : Fintype.card K = 2^m := Nat.card_eq_fintype_card.symm.trans size
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N ⊕ Fin R) ≤ Fintype.card K by simpa [fsize] using room)
  have outSize : Nat.card ((𝔽₂ N ⧸ V) × (Fin R → K)) = 2^(d+R*m) := by
    rw [Nat.card_prod,Nat.card_fun,ord,size,Nat.card_fin,pow_add,←pow_mul,Nat.mul_comm m R]
  have lift := lift_columns _ (quotient_columns V cov) tag
  let del : Fin R ↪ ((Fin N ⊕ Fin R) × K) :=
    ⟨fun j => (Sum.inr j,0),fun _ _ eq => Sum.inr.inj (congrArg Prod.fst eq)⟩
  let p := fun i => i ∉ Set.range del
  have cov' := drop_zero_columns lift p (by
    intro i hi
    obtain ⟨j,rfl⟩ : i ∈ Set.range del := Classical.byContradiction hi
    apply Prod.ext
    · rfl
    · funext l
      change 0 * _ = _
      simp)
  have card : Fintype.card (Subtype p) = (N+R)*2^m-R := by
    rw [show Fintype.card (Subtype p) = _ from Fintype.card_subtype_compl (fun i => i ∈ Set.range del),
      Fintype.card_range]
    simp [fsize]
  simpa only [card] using admits_of_columns _ cov' outSize

#print axioms drop_zero_columns
#print axioms quotient_columns
#print axioms admits_of_columns
#print axioms lift_admits
end Green40RedundancyLift
