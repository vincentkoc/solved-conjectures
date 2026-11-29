import Erdos722DisjointTripleEquivalence
import Erdos722SlopeProfileGeometry

/-! # Lifting changes of the quotient triples across their common subspace -/
namespace Erdos722.TripleEquivalence
open Module LinearMap SlopeCensus
noncomputable section
variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Finite X] [Finite Y]

omit [Finite X] in
theorem quotient_chart (K : Submodule F X) :
    ∃ e : (K × (X ⧸ K)) ≃ₗ[F] X,∀ p,K.mkQ (e p)=p.2 := by
  obtain ⟨D,h⟩ := K.exists_isCompl
  let c := K.quotientEquivOfIsCompl D h
  let e := ((LinearEquiv.refl F K).prodCongr c).trans (K.prodEquivOfIsCompl D h)
  refine ⟨e,fun p => ?_⟩
  change K.mkQ (p.1.val+(c p.2).val)=p.2
  rw [map_add,show K.mkQ p.1.val=0 from (Submodule.Quotient.mk_eq_zero K).mpr p.1.2,zero_add]
  exact Submodule.mk_quotientEquivOfIsCompl_apply h p.2

theorem lift_quotient {K : Submodule F X} {J : Submodule F Y} (dim : finrank F K=finrank F J)
    (f : (X ⧸ K) ≃ₗ[F] (Y ⧸ J)) : ∃ e : X ≃ₗ[F] Y,∀ x,J.mkQ (e x)=f (K.mkQ x) := by
  obtain ⟨c,hc⟩ := quotient_chart K
  obtain ⟨q,hq⟩ := quotient_chart J
  let m := (LinearEquiv.ofFinrankEq K J dim).prodCongr f
  let e := c.symm.trans (m.trans q)
  refine ⟨e,fun x => ?_⟩
  obtain ⟨p,rfl⟩ := c.surjective x
  change J.mkQ (q (m (c.symm (c p))))=f (K.mkQ (c p))
  rw [c.symm_apply_apply,hq,hc]
  rfl

omit [Finite X] in
theorem quotient_mem {K U : Submodule F X} (le : K≤U) (x : X) :
    K.mkQ x∈U.map K.mkQ ↔ x∈U := by
  change x∈(U.map K.mkQ).comap K.mkQ ↔ _
  rw [Submodule.comap_map_mkQ,sup_eq_right.mpr le]

theorem quotient_dim {K U : Submodule F X} (le : K≤U) :
    finrank F ↥(U.map K.mkQ)+finrank F K=finrank F U := by
  have e := lift_rank K (U.map K.mkQ)
  rw [Submodule.comap_map_mkQ,sup_eq_right.mpr le] at e
  exact e.symm

theorem match_common {K : Submodule F X} {J : Submodule F Y}
    (U : Fin 3 → Submodule F X) (V : Fin 3 → Submodule F Y)
    (ku : ∀ i,K≤U i) (jv : ∀ i,J≤V i)
    (uInt : ∀ i j,i≠j → U i⊓U j=K) (vInt : ∀ i j,i≠j → V i⊓V j=J)
    (amb : finrank F X=finrank F Y) (core : finrank F K=finrank F J)
    (size : ∀ i,finrank F (U i)=finrank F (V i))
    (span : finrank F ↥(U 0⊔(U 1⊔U 2))=finrank F ↥(V 0⊔(V 1⊔V 2))) :
    ∃ e : X ≃ₗ[F] Y,∀ i x,x∈U i ↔ e x∈V i := by
  let A (i : Fin 3) := (U i).map K.mkQ
  let B (i : Fin 3) := (V i).map J.mkQ
  let : Finite (X ⧸ K) := Finite.of_surjective _ K.mkQ_surjective
  let : Finite (Y ⧸ J) := Finite.of_surjective _ J.mkQ_surjective
  have qa (i j : Fin 3) (ne : i≠j) : Disjoint (A i) (A j) := map_pair (ku i) (ku j) (uInt i j ne)
  have qb (i j : Fin 3) (ne : i≠j) : Disjoint (B i) (B j) := map_pair (jv i) (jv j) (vInt i j ne)
  have dim (i) : finrank F (A i)=finrank F (B i) := by
    have u := quotient_dim (ku i)
    have v := quotient_dim (jv i)
    change finrank F (A i)+finrank F K=_ at u
    change finrank F (B i)+finrank F J=_ at v
    have z := size i
    omega
  have total : finrank F ↥(A 0⊔(A 1⊔A 2))=finrank F ↥(B 0⊔(B 1⊔B 2)) := by
    have u := quotient_dim ((ku 0).trans (le_sup_left : U 0≤U 0⊔(U 1⊔U 2)))
    have v := quotient_dim ((jv 0).trans (le_sup_left : V 0≤V 0⊔(V 1⊔V 2)))
    rw [Submodule.map_sup,Submodule.map_sup] at u v
    change finrank F ↥(A 0⊔(A 1⊔A 2))+finrank F K=_ at u
    change finrank F ↥(B 0⊔(B 1⊔B 2))+finrank F J=_ at v
    omega
  obtain ⟨f,hf⟩ := match_disjoint (A 0) (A 1) (A 2) (B 0) (B 1) (B 2) (dim 0) (dim 1) (dim 2)
    ⟨qa 0 1 (by decide),qa 0 2 (by decide),qa 1 2 (by decide)⟩
    ⟨qb 0 1 (by decide),qb 0 2 (by decide),qb 1 2 (by decide)⟩ (by
      have z := K.finrank_quotient_add_finrank
      have t := J.finrank_quotient_add_finrank
      omega) total
  obtain ⟨e,he⟩ := lift_quotient core f
  refine ⟨e,fun i x => ?_⟩
  rw [←quotient_mem (ku i),←quotient_mem (jv i),he]
  have same := hf (K.mkQ x)
  fin_cases i
  · exact same.1
  · exact same.2.1
  · exact same.2.2

#print axioms lift_quotient
#print axioms match_common
end
end Erdos722.TripleEquivalence
