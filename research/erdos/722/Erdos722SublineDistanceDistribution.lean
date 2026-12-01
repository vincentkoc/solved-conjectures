import Erdos722AgreementSublineOrders

/-! The high-agreement part of the full unframed distance distribution,
for any fixed accepted reference injection and any source subfield. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable {t s : OnePoint K} (ts : t≠s) (u : OnePoint K ↪ OnePoint L)
variable (hu : mapsPencil E F u t ∧ mapsPencil G H u s)

noncomputable def neighbors (t s : OnePoint K) (j : ℕ) : ℕ :=
  Nat.card {v : accepted E G F H t s // (agreementPoints u v.val).card=j}

include ep gp ec gc ts hu in
theorem geometric_neighbor_count (U : Subfield K) :
    neighbors E G F H u t s (Nat.card U+1)=(lines U).card*(fieldIndex U).totient := by
  classical
  let V := accepted E G F H t s
  let : Fintype V := by unfold V accepted;infer_instance
  let A (v : V) := agreementPoints u v.val
  have term (B : Finset (OnePoint K)) (hb : B∈lines U) :
      (univ.filter fun v : V ↦ A v=B).card=(fieldIndex U).totient := by
    obtain ⟨a,rfl⟩ := (mem_lines U B).mp hb
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card]
    exact exact_line_multiplicity E G F H ep gp ec gc ts u hu a U
  have eq : (univ.filter fun v : V ↦ (A v).card=Nat.card U+1)=
      univ.filter (fun v : V ↦ A v∈lines U) := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact agreement_order_iff E G F H ep gp ec gc ts u v.val hu v.prop U
  rw [neighbors,Nat.card_eq_fintype_card,Fintype.card_subtype]
  change (univ.filter fun v : V ↦ (A v).card=Nat.card U+1).card=_
  rw [eq,←sum_card_fiberwise_eq_card_filter,sum_congr rfl term,sum_const,nsmul_eq_mul,Nat.cast_id]

include ep gp ec gc ts hu in
theorem geometric_neighbor_formula (U : Subfield K) :
    neighbors E G F H u t s (Nat.card U+1)*(Nat.card U+1).choose 3=
      (Fintype.card K+1).choose 3*(fieldIndex U).totient := by
  have size := BlockRefinements.design_size (lines_design U)
  rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option] at size
  rw [geometric_neighbor_count E G F H ep gp ec gc ts u hu, mul_right_comm, size]

#print axioms neighbors
#print axioms geometric_neighbor_count
#print axioms geometric_neighbor_formula
end Erdos722.EmbeddingAgreements
