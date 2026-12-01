import Erdos722EmbeddingFrameCoordinates

/-! Bijection from arbitrary target frames and source field embeddings
to the injections passing the two local tests. -/
namespace Erdos722.SublineEmbeddings
open Matrix OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem accepted_parameters
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s) :
    Nonempty (((Fin 3 ↪ OnePoint L) × (K →+* L)) ≃
      {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil G H u s}) := by
  let P (u : OnePoint K ↪ OnePoint L) := mapsPencil E F u t ∧ mapsPencil G H u s
  let Φ (a : (Fin 3 ↪ OnePoint L) × (K →+* L)) : {u // P u} :=
    ⟨framedEmbedding a.1 a.2,(embedding_two_pencils E G F H ep gp ec gc ts _).mpr
      ⟨ef,gh,frameChart a.1,a.2,fun _ ↦ rfl⟩⟩
  refine ⟨Equiv.ofBijective Φ ⟨fun _ _ h ↦ framed_injective (congrArg Subtype.val h),?_⟩⟩
  rintro ⟨u,hu⟩
  let j := (standardFrame K).trans u
  let b := frameChart j
  let v := changeCharts 1 u b⁻¹
  have fixed (i : Fin 3) : v (standardFrame K i)=standardFrame L i := by
    change b⁻¹ • u ((1 : GL (Fin 2) K) • standardFrame K i)=_
    rw [one_smul,inv_smul_eq_iff]
    exact (frameChart_apply j i).symm
  obtain ⟨_,_,g,f,rep⟩ := (embedding_two_pencils E G F H ep gp ec gc ts _).mp hu
  have tests := (embedding_two_pencils E G F H ep gp ec gc (infty_ne_coe (0:K)) _).mpr
    ⟨ef,gh,g,f,rep⟩
  have vi : mapsPencil E F v ∞ :=
    maps_changeCharts E F 1 u b⁻¹ ∞ (by simpa only [one_smul] using tests.1)
  have vz : mapsPencil G H v (↑(0:K)) :=
    maps_changeCharts G H 1 u b⁻¹ (↑(0:K)) (by simpa only [one_smul] using tests.2)
  obtain ⟨h,hh⟩ := normalized_embedding_rigidity E G F H ep gp ec gc v (fixed 0) (fixed 1) (fixed 2) vi vz
  refine ⟨(j,h),Subtype.ext (Function.Embedding.ext fun p ↦ ?_)⟩
  have at' := congrArg (fun w : OnePoint K ↪ OnePoint L ↦ w p) hh
  change b⁻¹ • u ((1 : GL (Fin 2) K) • p)=fieldEmbedding h p at at'
  rw [one_smul,inv_smul_eq_iff] at at'
  exact at'.symm

theorem accepted_count
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s) :
    Nat.card {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil G H u s}=
      (Fintype.card L+1)*Fintype.card L*(Fintype.card L-1)*Nat.card (K →+* L) := by
  classical
  obtain ⟨e⟩ := accepted_parameters E G F H ep gp ec gc ef gh ts
  rw [←Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 3 ↪ OnePoint L),Fintype.card_embedding_eq]
  rw [show Fintype.card (OnePoint L)=Fintype.card L+1 from Fintype.card_option,Fintype.card_fin]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one]
  congr 1
  have cancel (n : ℕ) : n+1-2=n-1 := by omega
  simp only [Nat.add_sub_cancel, Nat.sub_zero, cancel]
  ring

#print axioms accepted_parameters
#print axioms accepted_count
end Erdos722.SublineEmbeddings
