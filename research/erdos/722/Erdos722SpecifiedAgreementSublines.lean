import Erdos722EmbeddingAgreementSets

/-! Each individual source subline occurs as an exact agreement set,
with multiplicity given by the totient of its field index. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint SublineInterpolation SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable {t s : OnePoint K} (ts : t≠s) (u : OnePoint K ↪ OnePoint L) (hu : mapsPencil E F u t ∧ mapsPencil G H u s)

def accepted (t s : OnePoint K) := {v : OnePoint K ↪ OnePoint L // mapsPencil E F v t ∧ mapsPencil G H v s}

include ep gp ec gc ts hu in
theorem exact_line_multiplicity (a : GL (Fin 2) K) (U : Subfield K) :
    Nat.card {v : accepted E G F H t s // agreementPoints u v.val=framedLine a U}=(fieldIndex U).totient := by
  obtain ⟨b,ub⟩ := realize_target_frame u a
  obtain ⟨f,uf,_⟩ := framed_factorization E G F H ep gp ec gc ts a b u hu ub
  obtain ⟨ef,gh,_⟩ := (embedding_two_pencils E G F H ep gp ec gc ts u).mp hu
  let D := {g : K →+* L // f.eqLocusField g=U}
  let V := {v : accepted E G F H t s // agreementPoints u v.val=framedLine a U}
  have acceptG (g : K →+* L) : mapsPencil E F (interpolant a b g) t ∧ mapsPencil G H (interpolant a b g) s := by
    apply (embedding_two_pencils E G F H ep gp ec gc ts _).mpr
    refine ⟨ef,gh,b*(a⁻¹.map g),g,fun p ↦ ?_⟩
    change b • (a⁻¹ • p).map g=(b*(a⁻¹.map g)) • fieldEmbedding g p
    rw [OnePoint.map_smul,mul_smul]
    rfl
  let Φ (g : D) : V := ⟨⟨interpolant a b g.val,acceptG g.val⟩,by
    rw [←uf,agree_interpolants,g.prop]⟩
  have inj : Function.Injective Φ := fun x y e ↦ Subtype.ext (interpolant_injective a b
    (congrArg (fun v : V ↦ v.val.val) e))
  have surj : Function.Surjective Φ := by
    rintro ⟨⟨v,test⟩,eq⟩
    have vb := line_forces_frame u v a b ub U (le_of_eq eq.symm)
    obtain ⟨g,vg,_⟩ := framed_factorization E G F H ep gp ec gc ts a b v test vb
    have field : f.eqLocusField g=U := by
      apply framedLine_injective a
      rw [←agree_interpolants a b f g,uf,vg]
      exact eq
    exact ⟨⟨g,field⟩,Subtype.ext (Subtype.ext vg)⟩
  exact (Nat.card_congr (Equiv.ofBijective Φ ⟨inj,surj⟩)).symm.trans (specified_agreement_field f U)

#print axioms accepted
#print axioms exact_line_multiplicity
end Erdos722.EmbeddingAgreements
