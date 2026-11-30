import Green51HistogramEventMeasures

/-! # Detecting total variation using only finite low multiplicities -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

theorem event_remainder (t : ℝ) (R S : Finset ℕ) :
    event_mass t (R\S)+event_mass t (R∩S)=event_mass t R := by
  have dis : Disjoint (R\S) (R∩S) := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)
  have eq : R\S∪(R∩S)=R := by ext x;simp only [mem_union,mem_sdiff,mem_inter];tauto
  unfold event_mass
  rw [←sum_union dis,eq]

theorem finite_witness {t η σ : ℝ} (tp : 0<t) (R S : Finset ℕ) (B A : Finset G)
    (tail : 1-event_mass t R+σ≤η) (far : η≤|observed B A S-event_mass t S|) :
    ∃ Q∈R.powerset,observed B A Q≤event_mass t Q-σ := by
  rcases le_abs.mp far with excess|deficit
  · refine ⟨R\S,mem_powerset.mpr sdiff_subset,?_⟩
    have dis : Disjoint (R\S) S := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 hy)
    have prob := observed_disjoint B A dis
    have mass := event_remainder t R S
    have part := event_mono tp (inter_subset_right : R∩S⊆S)
    linarith
  · refine ⟨R∩S,mem_powerset.mpr inter_subset_left,?_⟩
    have part := observed_mono B A (inter_subset_right : R∩S⊆S)
    have mass := event_union t R S
    have cap := (event_bounds tp (R∪S)).2
    linarith

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.event_remainder
#print axioms Green51NearCoverRigidity.finite_witness
