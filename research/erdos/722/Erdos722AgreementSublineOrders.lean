import Erdos722SpecifiedAgreementSublines
import Erdos722RefinementBlockCounts

/-! An agreement set of each allowed size belongs to the actual Steiner
subline design of that order. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint Sublines SublineInterpolation SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K]

noncomputable def lines (U : Subfield K) : Finset (Finset (OnePoint K)) :=
  letI : Fintype U := Fintype.ofFinite U
  design U

theorem mem_lines (U : Subfield K) (B : Finset (OnePoint K)) :
    B∈lines U ↔ ∃ a : GL (Fin 2) K,framedLine a U=B := by
  classical
  simp [lines,design,blocks,framedLine,eq_comm]

theorem lines_design (U : Subfield K) : (lines U).IsBlockDesign 3 (Nat.card U+1) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card]
  exact blocks_isBlockDesign U.subtype (Equiv.refl _)

theorem line_size (a : GL (Fin 2) K) (U : Subfield K) : (framedLine a U).card=Nat.card U+1 :=
  (lines_design U).1 _ ((mem_lines U _).mpr ⟨a,rfl⟩)

omit [DecidableEq K] in
theorem field_eq_of_size (U V : Subfield K) (h : Nat.card U=Nat.card V) : U=V := by
  exact le_antisymm ((subfield_le_size_iff U V).mpr ⟨1,by rw [pow_one,h]⟩)
    ((subfield_le_size_iff V U).mpr ⟨1,by rw [pow_one,h]⟩)

variable [Fintype L] (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable {t s : OnePoint K} (ts : t≠s) (u v : OnePoint K ↪ OnePoint L)
variable (hu : mapsPencil E F u t ∧ mapsPencil G H u s) (hv : mapsPencil E F v t ∧ mapsPencil G H v s)

include ep gp ec gc ts hu hv in
theorem agreement_order_iff (U : Subfield K) :
    (agreementPoints u v).card=Nat.card U+1 ↔ agreementPoints u v∈lines U := by
  constructor
  · intro sz
    have large : 2<(agreementPoints u v).card := by rw [sz];have := Finite.one_lt_card (α:=U);omega
    obtain ⟨a,V,h⟩ := three_agreements_subline E G F H ep gp ec gc ts u v hu hv large
    rw [h,line_size] at sz
    have eq := field_eq_of_size V U (by omega)
    exact (mem_lines U _).mpr ⟨a,eq ▸ h.symm⟩
  · exact (lines_design U).1 _

#print axioms lines
#print axioms mem_lines
#print axioms lines_design
#print axioms line_size
#print axioms field_eq_of_size
#print axioms agreement_order_iff
end Erdos722.EmbeddingAgreements
