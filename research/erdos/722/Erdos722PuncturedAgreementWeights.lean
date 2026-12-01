import Erdos722PlantedSublineAgreementMass

/-! Puncturing the point set changes agreement counts by the intersection
profile of projective sublines with the observed set. -/
namespace Erdos722.CircleAgreementSets
open Finset Matrix OnePoint CircleInterpolation SublinePencils SublineEmbeddings TwoPunctures
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

noncomputable def lineWeight (C : Finset (OnePoint K)) : ℕ :=
  if h : isSubfieldLine C then Nat.totient (Module.finrank h.choose K) else 0

omit [Fintype K] in
theorem lineWeight_of_rep (S : Subfield K) (C : Finset (OnePoint K)) (a : GL (Fin 2) K)
    (rep : ∀ z,a • z∈C ↔ overField S z) [Finite K] :
    lineWeight C=Nat.totient (Module.finrank S K) := by
  classical
  have H : isSubfieldLine C := ⟨S,a,rep⟩
  let : Fintype S := Fintype.ofFinite _
  let : Fintype H.choose := Fintype.ofFinite _
  obtain ⟨b,hb⟩ := H.choose_spec
  have first := congrArg card (subfield_support_eq S a rep)
  have second := congrArg card (subfield_support_eq H.choose b hb)
  rw [embedded_size] at first second
  have same := subfields_same_card H.choose S (by omega)
  rw [lineWeight,dif_pos H,same]

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem high_locus_events (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (P : Finset (OnePoint K) → Prop) [DecidablePred P]
    (high : ∀ C,P C → 3≤C.card) :
    ((fullMaps E F).filter (fun v ↦ P (locus v u))).card=
      ∑ C∈univ.filter (fun C ↦ isSubfieldLine C ∧ P C),lineWeight C := by
  classical
  let T := (fullMaps E F).filter (fun v ↦ P (locus v u))
  let B := univ.filter (fun C ↦ isSubfieldLine C ∧ P C)
  have maps : (T : Set _).MapsTo (fun v ↦ locus v u) B := by
    intro v hv
    obtain ⟨hv,hP⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,three_agreements E F ep ec hv hu (high _ hP),hP⟩
  refine (card_eq_sum_card_fiberwise maps).trans (sum_congr rfl fun C hC ↦ ?_)
  obtain ⟨⟨S,a,rep⟩,pc⟩ := (mem_filter.mp hC).2
  have same : T.filter (fun v ↦ locus v u=C)=(fullMaps E F).filter (fun v ↦ locus v u=C) := by
    ext v
    simp only [T,mem_filter]
    exact ⟨fun ⟨⟨h,_⟩,e⟩ ↦ ⟨h,e⟩,fun ⟨h,e⟩ ↦ ⟨⟨h,e ▸ pc⟩,e⟩⟩
  rw [same,exact_line_mass E F ep ec u hu S a C rep,lineWeight_of_rep S C a rep]

theorem punctured_pattern (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (A B : Finset (OnePoint K)) (large : 3≤B.card) :
    ((fullMaps E F).filter (fun v ↦ A ∩ locus v u=B)).card=
      ∑ C∈univ.filter (fun C ↦ isSubfieldLine C ∧ A ∩ C=B),lineWeight C := by
  apply high_locus_events E F ep ec u hu (fun C ↦ A ∩ C=B)
  intro C h
  exact large.trans (h ▸ card_le_card (inter_subset_right (s₁:=A) (s₂:=C)))

theorem punctured_high_count (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (A : Finset (OnePoint K)) (j : ℕ) (large : 3≤j) :
    ((fullMaps E F).filter (fun v ↦ (A ∩ locus v u).card=j)).card=
      ∑ C∈univ.filter (fun C ↦ isSubfieldLine C ∧ (A ∩ C).card=j),lineWeight C := by
  apply high_locus_events E F ep ec u hu (fun C ↦ (A ∩ C).card=j)
  intro C h
  exact large.trans (h ▸ card_le_card (inter_subset_right (s₁:=A) (s₂:=C)))

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.lineWeight
#print axioms Erdos722.CircleAgreementSets.lineWeight_of_rep
#print axioms Erdos722.CircleAgreementSets.high_locus_events
#print axioms Erdos722.CircleAgreementSets.punctured_pattern
#print axioms Erdos722.CircleAgreementSets.punctured_high_count
