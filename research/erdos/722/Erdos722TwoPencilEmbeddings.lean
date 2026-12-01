import Erdos722NormalizedEmbeddingRigidity

/-! Two prescribed pencils classify embeddings into another finite
projective line, including proper images and different scalar subfields. -/
namespace Erdos722.SublineEmbeddings
open Matrix OnePoint SublinePencils Finset
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem embedding_two_pencils
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    {t s : OnePoint K} (ts : t≠s) (u : OnePoint K ↪ OnePoint L) :
    mapsPencil E F u t ∧ mapsPencil G H u s ↔
      Nat.card E=Nat.card F ∧ Nat.card G=Nat.card H ∧
        ∃ (g : GL (Fin 2) L) (f : K →+* L),∀ p,u p=g • (fieldEmbedding f) p := by
  constructor
  · rintro ⟨ut,us⟩
    refine ⟨pencil_orders E F ut,pencil_orders G H us,?_⟩
    have ambient : 2<Fintype.card (OnePoint K) := by
      rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]
      have := Fintype.one_lt_card (α:=K)
      omega
    obtain ⟨z,zt,zs⟩ := third_of_card ambient t s
    obtain ⟨a,ai,az,ao⟩ := Sublines.exists_frame ts zt.symm zs.symm
    obtain ⟨b,bi,bz,bo⟩ := Sublines.exists_frame (u.injective.ne ts) (u.injective.ne zt.symm) (u.injective.ne zs.symm)
    let v := changeCharts a u b⁻¹
    have fixed (x : OnePoint K) (y : OnePoint L) (h : b • y=u (a • x)) : v x=y := by
      change b⁻¹ • u (a • x)=y
      rw [←h,inv_smul_smul]
    obtain ⟨f,hf⟩ := normalized_embedding_rigidity E G F H ep gp ec gc v
      (fixed _ _ (ai ▸ bi)) (fixed _ _ (az ▸ bz)) (fixed _ _ (ao ▸ bo))
      (maps_changeCharts E F a u b⁻¹ ∞ (ai ▸ ut))
      (maps_changeCharts G H a u b⁻¹ (↑(0:K)) (az ▸ us))
    refine ⟨b*((a⁻¹).map f),f,fun p ↦ ?_⟩
    have hv := congrArg (fun w : OnePoint K ↪ OnePoint L ↦ w (a⁻¹ • p)) hf
    change b⁻¹ • u (a • a⁻¹ • p)=(a⁻¹ • p).map f at hv
    rw [smul_inv_smul,OnePoint.map_smul] at hv
    rw [mul_smul]
    exact inv_smul_eq_iff.mp hv
  · rintro ⟨ef,gh,g,f,h⟩
    have pass (A : Subfield K) (B : Subfield L) [Fintype A] [Fintype B]
        (ab : Nat.card A=Nat.card B) (x : OnePoint K) : mapsPencil A B u x := by
      intro D hD hx
      have hh := sends_projective B g (fieldEmbedding f x) _ (field_maps_block A B ab f hD)
        ((mem_map' _).mpr hx)
      rw [Finset.map_map] at hh
      exact (show (fieldEmbedding f).trans (MulAction.toPerm g).toEmbedding=u from
        Function.Embedding.ext fun p ↦ (h p).symm) ▸ hh
    exact ⟨pass E F ef t,pass G H gh s⟩

#print axioms embedding_two_pencils
end Erdos722.SublineEmbeddings
