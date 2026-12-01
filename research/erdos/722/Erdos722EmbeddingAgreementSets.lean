import Erdos722FramedAgreementCounts
import Erdos722PartialSublineInterpolation
import Erdos722EmbeddingFrameCoordinates

/-! Three agreements force the whole agreement set of arbitrary two-pencil
injections to be a source subline, without prescribing a common frame. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint Sublines SublineInterpolation SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

theorem realize_target_frame (u : OnePoint K ↪ OnePoint L) (a : GL (Fin 2) K) :
    ∃ b : GL (Fin 2) L,carriesFrame a b u := by
  let j := ((standardFrame K).trans (MulAction.toPerm a).toEmbedding).trans u
  exact ⟨frameChart j,(frameChart_apply j 0).symm,(frameChart_apply j 1).symm,(frameChart_apply j 2).symm⟩

variable [Fintype K]

theorem both_carry_frame (u v : OnePoint K ↪ OnePoint L) (a : GL (Fin 2) K) (b : GL (Fin 2) L)
    (hu : carriesFrame a b u) (i : a • ∞∈agreementPoints u v)
    (z : a • (↑(0:K) : OnePoint K)∈agreementPoints u v) (o : a • (↑(1:K) : OnePoint K)∈agreementPoints u v) :
    carriesFrame a b v :=
  ⟨(mem_filter.mp i).2.symm.trans hu.1,(mem_filter.mp z).2.symm.trans hu.2.1,(mem_filter.mp o).2.symm.trans hu.2.2⟩

theorem line_forces_frame (u v : OnePoint K ↪ OnePoint L) (a : GL (Fin 2) K) (b : GL (Fin 2) L)
    (hu : carriesFrame a b u) (U : Subfield K) (le : framedLine a U⊆agreementPoints u v) :
    carriesFrame a b v :=
  both_carry_frame u v a b hu (le (infinity_mem_line a U)) (le ((affine_mem_line a U 0).mpr U.zero_mem))
    (le ((affine_mem_line a U 1).mpr U.one_mem))

variable [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable {t s : OnePoint K} (ts : t≠s)
variable (u v : OnePoint K ↪ OnePoint L) (hu : mapsPencil E F u t ∧ mapsPencil G H u s)
variable (hv : mapsPencil E F v t ∧ mapsPencil G H v s)

include ep gp ec gc ts hu hv in
theorem three_agreements_subline (large : 2<(agreementPoints u v).card) :
    ∃ (a : GL (Fin 2) K) (U : Subfield K),agreementPoints u v=framedLine a U := by
  obtain ⟨i,z,o,hi,hz,ho,iz,io,zo⟩ := two_lt_card_iff.mp large
  obtain ⟨a,ai,az,ao⟩ := exists_frame iz io zo
  obtain ⟨b,ub⟩ := realize_target_frame u a
  have vb := both_carry_frame u v a b ub (ai ▸ hi) (az ▸ hz) (ao ▸ ho)
  obtain ⟨f,ef,_⟩ := framed_factorization E G F H ep gp ec gc ts a b u hu ub
  obtain ⟨g,eg,_⟩ := framed_factorization E G F H ep gp ec gc ts a b v hv vb
  exact ⟨a,f.eqLocusField g,ef ▸ eg ▸ agree_interpolants a b f g⟩

#print axioms realize_target_frame
#print axioms both_carry_frame
#print axioms line_forces_frame
#print axioms three_agreements_subline
end Erdos722.EmbeddingAgreements
