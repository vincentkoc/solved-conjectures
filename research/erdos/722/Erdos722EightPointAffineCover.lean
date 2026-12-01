import Erdos722MatchedPoleTransports
import Erdos722EightPointInverseCharts
import Mathlib.FieldTheory.Finite.GaloisField

/-! In order eight the folded cover preserves the entire binary affine group. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint OctetCharts
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [CharP K 2] in
theorem overlap_invariant (e : Equiv.Perm K) (v : Equiv.Perm (OnePoint K))
    (h : ∀ t B,B.map e.toEmbedding∈row (v t) ↔ B∈row t) (s t : OnePoint K) :
    overlap (v s) (v t)=overlap s t := by
  classical
  have eq : (row s ∩ row t).map e.finsetCongr.toEmbedding=row (v s) ∩ row (v t) := by
    ext C
    obtain ⟨B,rfl⟩ := e.finsetCongr.surjective C
    rw [mem_map_equiv,Equiv.symm_apply_apply,mem_inter,mem_inter]
    exact and_congr (h s B).symm (h t B).symm
  rw [overlap,←eq,card_map]
  rfl

theorem affine_row_fixed_eight (hq : Fintype.card K=8) (e : Equiv.Perm K) (he : mapsCover e) :
    carriesRow e ∞ ∞ := by
  obtain ⟨v,hv⟩ := induced_row_permutation hq.ge e he
  have fix : v ∞=∞ := by
    cases hs : v ∞ with
    | infty => rfl
    | coe s =>
      let t := s+1
      have ne : s≠t := by simp [t]
      let r := v.symm (↑t)
      have hr : v r=(↑t : OnePoint K) := v.apply_symm_apply _
      have hn : r≠∞ := fun eq ↦ ne (coe_eq_coe.mp ((hs.symm.trans (eq ▸ hr))))
      have zero : overlap (∞ : OnePoint K) r=0 := by
        cases h : r with
        | infty => exact (hn h).elim
        | coe a =>
          have hh := affine_pair_profile a
          rw [hq] at hh
          norm_num at hh
          omega
      have hh := overlap_invariant e v hv ∞ r
      rw [hs,hr,zero] at hh
      have pos := finite_pair_profile ne
      rw [hh,hq] at pos
      norm_num at pos
  exact fun B hb ↦ fix ▸ (hv ∞ B).mpr hb

omit [DecidableEq K] [CharP K 2] in
theorem transfer_inverse_image {L : Type*} [Field L] [Fintype L] (σ : K ≃+* L)
    (cert : ∀ f : Equiv.Perm L,f 0=0 → f 1=1 → (∀ x y,f (x+y)=f x+f y) →
      ∃ s : L,carriesRow f (↑(0:L)) (↑s)) (e : Equiv.Perm K) (e0 : e 0=0)
    (e1 : e 1=1) (add : ∀ x y,e (x+y)=e x+e y) : ∃ s : K,carriesRow e (↑(0:K)) (↑s) := by
  let g := (σ.symm.toEquiv.trans e).trans σ.toEquiv
  have zero : g 0=0 := by change σ (e (σ.symm 0))=0; simp [e0]
  have one : g 1=1 := by change σ (e (σ.symm 1))=1; simp [e1]
  have ga (x y : L) : g (x+y)=g x+g y := by change σ (e (σ.symm (x+y)))=_; rw [map_add,add,map_add]; rfl
  obtain ⟨s,hs⟩ := cert g zero one ga
  refine ⟨σ.symm s,fun B hb ↦ ?_⟩
  have input := (field_row σ (↑(0:K)) B).mpr hb
  change B.map σ.toEquiv.toEmbedding∈row (↑(σ 0) : OnePoint L) at input
  rw [map_zero] at input
  have out := hs (B.map σ.toEquiv.toEmbedding) input
  have back := field_row σ (↑(σ.symm s)) (B.map e.toEmbedding)
  change (B.map e.toEmbedding).map σ.toEquiv.toEmbedding∈row (↑(σ (σ.symm s)) : OnePoint L) ↔
    B.map e.toEmbedding∈row (↑(σ.symm s) : OnePoint K) at back
  rw [σ.apply_symm_apply] at back
  refine back.mp ?_
  have eq : σ.toEquiv.toEmbedding.trans g.toEmbedding = e.toEmbedding.trans σ.toEquiv.toEmbedding := by
    ext x
    change σ (e (σ.symm (σ x)))=σ (e x)
    rw [σ.symm_apply_apply]
  simpa only [map_map,eq] using out

omit [DecidableEq K] [CharP K 2] in
theorem cubic_inverse_image (hq : Fintype.card K=8) (e : Equiv.Perm K) (e0 : e 0=0)
    (e1 : e 1=1) (add : ∀ x y,e (x+y)=e x+e y) : ∃ s : K,carriesRow e (↑(0:K)) (↑s) :=
  transfer_inverse_image (FiniteField.ringEquivOfCardEq (hq.trans octet_card.symm)) normalized_octet_row e e0 e1 add

theorem order_eight_iff (hq : Fintype.card K=8) (e : Equiv.Perm K) : mapsCover e ↔ carriesRow e ∞ ∞ := by
  refine ⟨affine_row_fixed_eight hq e,fun aff ↦ ?_⟩
  obtain ⟨g,a,b,ha,rfl,g0,g1,ag,add⟩ := normalize_affine_row e aff
  obtain ⟨s,hs⟩ := cubic_inverse_image hq g g0 g1 add
  apply cover_trans (additive_covers g ag add hs)
  exact fun t ↦ ⟨_,fun B ↦ affine_transport t B a b ha⟩

#print axioms overlap_invariant
#print axioms affine_row_fixed_eight
#print axioms transfer_inverse_image
#print axioms cubic_inverse_image
#print axioms order_eight_iff
end Erdos722.FoldedSystems
