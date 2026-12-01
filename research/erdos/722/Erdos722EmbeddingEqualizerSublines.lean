import Erdos722FiniteCircleLandmarkProfiles
import Erdos722SublineUniquenessDegree

/-! After normalizing any three agreements, the entire point agreement
set is the projective line over the equalizer subfield of two field maps. -/
namespace Erdos722.CircleAgreementSets
open Finset Matrix OnePoint CircleInterpolation SublinePencils SublineEmbeddings TwoPunctures
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

noncomputable def locus (u v : OnePoint K ↪ OnePoint L) := univ.filter (fun z ↦ u z=v z)

omit [Fintype L] in
theorem chart_locus (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f g : K →+* L) (z : OnePoint K) :
    a • z∈locus (charted a b f) (charted a b g) ↔ overField (f.eqLocusField g) z := by
  simp only [locus,mem_filter,mem_univ,true_and,charted_at,(MulAction.injective b).eq_iff]
  cases z with
  | infty => exact iff_of_true rfl trivial
  | coe x => exact coe_eq_coe

omit [Fintype L] in
theorem chart_set (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f g : K →+* L) :
    let S := f.eqLocusField g
    letI : Fintype S := Fintype.ofFinite S
    locus (charted a b f) (charted a b g)=Sublines.subline S.subtype (Equiv.refl _) a := by
  let S := f.eqLocusField g
  let : Fintype S := Fintype.ofFinite _
  exact subfield_support_eq S a (chart_locus a b f g)

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem paired_charts (ep : E≠⊤) (ec : 2<Fintype.card E) {u v : OnePoint K ↪ OnePoint L}
    (hu : u∈fullMaps E F) (hv : v∈fullMaps E F) (h : Fin 3 ↪ OnePoint K) (agree : ∀ i,u (h i)=v (h i)) :
    let a := frameChart h
    let b := frameChart (h.trans u)
    ∃ f g : K →+* L,u=charted a b f ∧ v=charted a b g := by
  let a := frameChart h
  let b := frameChart (h.trans u)
  have uf : fitsFrame a b u := fun i ↦ by change u (frameChart h • _)=frameChart (h.trans u) • _;rw [frameChart_apply,frameChart_apply];rfl
  have vf : fitsFrame a b v := fun i ↦ by change v (frameChart h • _)=frameChart (h.trans u) • _;rw [frameChart_apply,frameChart_apply,←agree i];rfl
  obtain ⟨_,f,ef⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hu).2 uf
  obtain ⟨_,g,eg⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hv).2 vf
  exact ⟨f,g,ef,eg⟩

theorem three_agreements (ep : E≠⊤) (ec : 2<Fintype.card E) {u v : OnePoint K ↪ OnePoint L}
    (hu : u∈fullMaps E F) (hv : v∈fullMaps E F) (three : 3≤(locus u v).card) : isSubfieldLine (locus u v) := by
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq three
  let j := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans size)).symm
  let h := j.toEmbedding.trans (Function.Embedding.subtype (·∈T))
  have agree (i : Fin 3) : u (h i)=v (h i) := (mem_filter.mp (sub (j i).property)).2
  obtain ⟨f,g,ef,eg⟩ := paired_charts E F ep ec hu hv h agree
  rw [ef,eg]
  exact ⟨_,_,chart_locus _ _ f g⟩

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.locus
#print axioms Erdos722.CircleAgreementSets.chart_locus
#print axioms Erdos722.CircleAgreementSets.chart_set
#print axioms Erdos722.CircleAgreementSets.paired_charts
#print axioms Erdos722.CircleAgreementSets.three_agreements
