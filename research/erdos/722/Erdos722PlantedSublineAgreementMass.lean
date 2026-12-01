import Erdos722EmbeddingEqualizerSublines
import Erdos722RelativeFieldAgreementMass

/-! Each projective copy of a specified subfield is the full agreement
locus with a fixed circle embedding exactly φ([K:S]) times. -/
namespace Erdos722.CircleAgreementSets
open Finset Matrix OnePoint CircleInterpolation SublinePencils SublineEmbeddings TwoPunctures
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

omit [Fintype L] in
theorem field_of_chart_locus (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f g : K →+* L)
    (S : Subfield K) (C : Finset (OnePoint K)) (rep : ∀ z,a • z∈C ↔ overField S z) :
    locus (charted a b g) (charted a b f)=C ↔ g.eqLocusField f=S := by
  constructor
  · intro eq
    ext x
    exact ((chart_locus a b g f (x : OnePoint K)).symm.trans (eq ▸ rep (x : OnePoint K)))
  · intro eq
    ext x
    obtain ⟨z,rfl⟩ := (MulAction.toPerm a).surjective x
    change a • z∈_ ↔ a • z∈C
    rw [chart_locus,eq,rep]

omit [DecidableEq K] [Fintype K] in
theorem standard_over (S : Subfield K) (i : Fin 3) : overField S (standardFrame K i) := by
  fin_cases i
  · trivial
  · exact S.zero_mem
  · exact S.one_mem

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

noncomputable def exact_line_equiv (ep : E≠⊤) (ec : 2<Fintype.card E) (ef : Nat.card E=Nat.card F)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L)
    (S : Subfield K) (C : Finset (OnePoint K)) (rep : ∀ z,a • z∈C ↔ overField S z) :
    {g : K →+* L // g.eqLocusField f=S} ≃
      {v : OnePoint K ↪ OnePoint L // v∈fullMaps E F ∧ locus v (charted a b f)=C} := by
  let toV : {g : K →+* L // g.eqLocusField f=S} →
      {v : OnePoint K ↪ OnePoint L // v∈fullMaps E F ∧ locus v (charted a b f)=C} :=
    fun g ↦ ⟨charted a b g.val,mem_filter.mpr ⟨mem_univ _,charted_full E F ef a b g.val⟩,
      (field_of_chart_locus a b f g.val S C rep).mpr g.property⟩
  apply Equiv.ofBijective toV
  constructor
  · intro g h eq
    exact Subtype.ext (charted_injective a b (congrArg Subtype.val eq))
  · rintro ⟨v,hv,lc⟩
    have fr : fitsFrame a b v := by
      intro i
      have hc := (rep (standardFrame K i)).mpr (standard_over S i)
      rw [←lc] at hc
      exact (mem_filter.mp hc).2.trans (charted_frame a b f i)
    obtain ⟨_,g,vg⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hv).2 fr
    subst v
    exact ⟨⟨g,(field_of_chart_locus a b f g S C rep).mp lc⟩,rfl⟩

theorem exact_line_mass (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (S : Subfield K) (a : GL (Fin 2) K) (C : Finset (OnePoint K))
    (rep : ∀ z,a • z∈C ↔ overField S z) :
    ((fullMaps E F).filter (fun v ↦ locus v u=C)).card=Nat.totient (Module.finrank S K) := by
  classical
  let h := (standardFrame K).trans (MulAction.toPerm a).toEmbedding
  let b := frameChart (h.trans u)
  have fr : fitsFrame a b u := by
    intro i
    rw [frameChart_apply]
    rfl
  obtain ⟨ef,f,uf⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hu).2 fr
  let T := (fullMaps E F).filter (fun v ↦ locus v (charted a b f)=C)
  have mem (v : OnePoint K ↪ OnePoint L) : v∈T ↔ v∈fullMaps E F ∧ locus v (charted a b f)=C := mem_filter
  have sz : T.card=Nat.card {v : OnePoint K ↪ OnePoint L // v∈fullMaps E F ∧ locus v (charted a b f)=C} := by
    rw [←Nat.card_congr (Equiv.subtypeEquivRight mem),Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [uf]
  exact sz.trans ((Nat.card_congr (exact_line_equiv E F ep ec ef a b f S C rep)).symm.trans (equalizer_mass S f))

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.field_of_chart_locus
#print axioms Erdos722.CircleAgreementSets.standard_over
#print axioms Erdos722.CircleAgreementSets.exact_line_equiv
#print axioms Erdos722.CircleAgreementSets.exact_line_mass
