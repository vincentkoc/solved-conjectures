import BinaryProfilePairings

/-! Recover the labelled endpoint equivalence of the original problem from an unlabelled matching. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

variable {V : Type*} [Fintype V]

abbrev Edge (f : Pairing V) := {x : V // Fintype.equivFin V x < Fintype.equivFin V (f.mate x)}

noncomputable def endpoint (f : Pairing V) (x : Edge f × Fin 2) : V :=
  if x.2=0 then x.1.val else f.mate x.1.val

theorem endpoint_bijective (f : Pairing V) : Function.Bijective (endpoint f) := by
  classical
  let r := Fintype.equivFin V
  have excluded (x y : Edge f) : x.val ≠ f.mate y.val := by
    intro eq
    have back : f.mate x.val = y.val := by rw [eq,f.back]
    have lo : r x.val < r (f.mate x.val) := x.property
    have hi : r y.val < r (f.mate y.val) := y.property
    rw [back] at lo
    rw [←eq] at hi
    exact (lt_asymm lo hi)
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    fin_cases i <;> fin_cases j <;> simp [endpoint] at h ⊢
    · exact Subtype.ext h
    · exact (excluded x y h).elim
    · exact (excluded y x h.symm).elim
    · exact Subtype.ext (f.back.injective h)
  · intro x
    rcases lt_trichotomy (r x) (r (f.mate x)) with h|h|h
    · exact ⟨(⟨x,h⟩,0),rfl⟩
    · exact (f.free x (r.injective h.symm)).elim
    · have he : r (f.mate x) < r (f.mate (f.mate x)) := by simpa [f.back x] using h
      refine ⟨(⟨f.mate x,he⟩,1),?_⟩
      simpa [endpoint] using f.back x

noncomputable def edgeLabels (f : Pairing V) : Edge f × Fin 2 ≃ V :=
  Equiv.ofBijective (endpoint f) (endpoint_bijective f)

theorem labels_recover (f : Pairing V) : fromLabels (edgeLabels f) = f := by
  apply Pairing.ext
  funext x
  obtain ⟨⟨e,i⟩,rfl⟩ := (edgeLabels f).surjective x
  fin_cases i
  · exact (endpoints (edgeLabels f) e).1
  · exact (endpoints (edgeLabels f) e).2.trans (f.back e.val).symm

variable {I D : Type*} [Fintype I] [DecidableEq D]

noncomputable def reindexByFibers {E : Type*} [Fintype E] (v : I → D) (c : E → D)
    (counts : ∀ b, Fintype.card {i // v i=b} = Fintype.card {x // c x=b}) : I ≃ E :=
  (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight (fun b =>
    Fintype.equivOfCardEq (counts b))).trans (Equiv.sigmaFiberEquiv c))

theorem reindex_label {E : Type*} [Fintype E] (v : I → D) (c : E → D)
    (counts : ∀ b, Fintype.card {i // v i=b} = Fintype.card {x // c x=b}) (i : I) :
    c (reindexByFibers v c counts i) = v i := by
  classical
  exact ((Fintype.equivOfCardEq (counts (v i))) (⟨i,rfl⟩ : {j // v j=v i})).property

#print axioms Arxiv.«2607.08630».ProfileCounts.edgeLabels
#print axioms Arxiv.«2607.08630».ProfileCounts.labels_recover
#print axioms Arxiv.«2607.08630».ProfileCounts.reindex_label

end Arxiv.«2607.08630».ProfileCounts
