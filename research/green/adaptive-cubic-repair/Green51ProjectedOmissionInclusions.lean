import Green51TraceLabelInclusions
import Green51SurvivingLabelEnumeration
import Green51DependentSurvivorEstimates

/-! # Projection inclusion bounds for an independent set of first coordinates -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51RandomCubicWindow
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem independent_lift_rank {r : ℕ} (s y : Fin r → K) (ind : LinearIndependent F s) :
    tupleRank (fun i => (s i,y i))=r := by
  have lifts : LinearIndependent F (fun i => (s i,y i)) := LinearIndependent.of_comp (LinearMap.fst F K K) ind
  simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card lifts

theorem projected_inclusion (H R : Finset K) (sub : R ⊆ H) (w : F) (n : ℕ)
    (ind : LinearIndependent F (fun x : R => (x:K))) :
    event_mean (fun u : Fin n → K×K => R ⊆ (omitted (H ×ˢ univ) w u).image Prod.fst)
      ≤ ((Fintype.card K:ℝ)*rate n)^R.card := by
  classical
  let D := H ×ˢ (univ : Finset K)
  let lifts := fun (y : Fin R.card → K) (i : Fin R.card) => (listing R i,y i)
  have occurs (u : Fin n → K×K) : R ⊆ (omitted D w u).image Prod.fst →
      ∃ y∈(univ : Finset (Fin R.card → K)),tupleSet (lifts y)⊆omitted D w u := by
    intro hr
    have pick (i : Fin R.card) : ∃ y : K,(listing R i,y)∈omitted D w u := by
      obtain ⟨⟨a,b⟩,hb,ha⟩ := mem_image.mp (hr (labelEquiv R i).property)
      change a=listing R i at ha
      exact ⟨b,by simpa only [←ha] using hb⟩
    choose y hy using pick
    refine ⟨y,mem_univ _,?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := (tuple_mem _ _).mp hp
    exact hy i
  let prob := fun (y : Fin R.card → K) (u : Fin n → K×K) => tupleSet (lifts y)⊆omitted D w u
  have bd := marked_union univ prob
  have each (y : Fin R.card → K) : event_mean (prob y)=(rate n)^R.card := by
    have inside (i : Fin R.card) : lifts y i∈D := mem_product.mpr ⟨sub (labelEquiv R i).property,mem_univ _⟩
    have rank := independent_lift_rank (listing R) y (ind.comp (labelEquiv R) (labelEquiv R).injective)
    exact (tuple_inclusion D w n R.card (lifts y) inside).trans (passing_mass_full _ _ _ rank)
  calc
    _ ≤ event_mean (fun u => ∃ y∈univ,prob y u) := by
      apply finite_mean_mono
      intro u
      split_ifs with h h' h'
      · rfl
      · exact (h' (occurs u h)).elim
      · norm_num
      · rfl
    _ ≤ _ := bd
    _ = _ := by simp [each,mul_pow]

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.independent_lift_rank
#print axioms Green51AdaptiveShearRepair.projected_inclusion
