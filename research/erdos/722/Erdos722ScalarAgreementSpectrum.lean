import Erdos722PuncturedAgreementWeights
import Erdos722RefinementBlockCounts

/-! Unpunctured high agreement counts are constant on sublines of a
given scalar order. Count these sublines through triples of points. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint Matrix CircleInterpolation SublinePencils TwoPunctures
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

theorem weight_of_block (S : Subfield K) [Fintype S] (C : Finset (OnePoint K)) (hc : C∈design S) :
    lineWeight C=Nat.totient (Module.finrank S K) := by
  classical
  simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and] at hc
  obtain ⟨a,rfl⟩ := hc
  apply lineWeight_of_rep S _ a
  intro z
  have eq : S.subtype.fieldRange=S := by ext x;simp
  rw [subline_support,eq]

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem scalar_spectrum (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L) (hu : u∈fullMaps E F)
    (S : Subfield K) [Fintype S] :
    ((fullMaps E F).filter (fun v ↦ (locus v u).card=Nat.card S+1)).card=
      (design S).card*Nat.totient (Module.finrank S K) := by
  classical
  have large : 3≤Nat.card S+1 := by
    have := Fintype.one_lt_card (α:=S)
    rw [Nat.card_eq_fintype_card]
    omega
  have eq : univ.filter (fun C : Finset (OnePoint K) ↦ isSubfieldLine C ∧ C.card=Nat.card S+1)=design S := by
    ext C
    simp only [mem_filter,mem_univ,true_and,design,supports_of_order]
  have count := high_locus_events E F ep ec u hu (fun C ↦ C.card=Nat.card S+1) (fun C h ↦ h ▸ large)
  rw [eq] at count
  refine count.trans ?_
  rw [sum_congr rfl (weight_of_block S),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem scalar_agreement_formula (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L) (hu : u∈fullMaps E F)
    (S : Subfield K) [Fintype S] :
    ((fullMaps E F).filter (fun v ↦ (locus v u).card=Nat.card S+1)).card=
      ((Nat.card K+1).choose 3 / (Nat.card S+1).choose 3)*Nat.totient (Module.finrank S K) := by
  have count := BlockRefinements.design_size (Sublines.blocks_isBlockDesign S.subtype (Equiv.refl _))
  change (design S).card*(Fintype.card S+1).choose 3=(Fintype.card (OnePoint K)).choose 3 at count
  rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option] at count
  have pos : 0<(Fintype.card S+1).choose 3 := Nat.choose_pos (by have := Fintype.one_lt_card (α:=S);omega)
  rw [scalar_spectrum E F ep ec u hu S,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←count,Nat.mul_div_cancel _ pos]

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.weight_of_block
#print axioms Erdos722.CircleAgreementSets.scalar_spectrum
#print axioms Erdos722.CircleAgreementSets.scalar_agreement_formula
