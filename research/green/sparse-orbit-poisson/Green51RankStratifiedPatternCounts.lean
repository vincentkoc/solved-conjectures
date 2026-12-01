import Green51DependentPatternCounts

/-! # Rank-stratified counts for distinct tuples of test cells -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def tupleRank {r : ℕ} (x : Fin r → V) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range x))

noncomputable def rankRows (D : Finset V) (r d : ℕ) : Finset (Fin r → V) :=
  (draws D r).filter (fun x => tupleRank x=d)

noncomputable def distinctRows (D : Finset V) (r d : ℕ) : Finset (Fin r → V) :=
  (rankRows D r d).filter (fun x => Function.Injective x ∧ ∀ i,x i ≠ 0)

noncomputable def patternRows (D : Finset V) {r d : ℕ} (p : Fin r → Finset (Fin d)) :
    Finset (Fin r → V) :=
  if h : ∃ i,2≤(p i).card then (constrained D (p h.choose)).image (assembly p) else ∅

theorem rank_covers (D : Finset V) (r d : ℕ) :
    rankRows D r d ⊆ univ.biUnion (fun p : Fin r → Finset (Fin d) =>
      (draws D d).image (assembly p)) := by
  classical
  intro x hx
  obtain ⟨dom,dim⟩ := mem_filter.mp hx
  obtain ⟨m,hm,b,_,p,eq⟩ := basis_pattern x
  have md : m=d := hm.trans dim
  clear hm
  subst m
  have vals := Fintype.mem_piFinset.mp dom
  exact mem_biUnion.mpr ⟨p,mem_univ _,mem_image.mpr
    ⟨x ∘ b,Fintype.mem_piFinset.mpr (fun j => vals (b j)),eq.symm⟩⟩

theorem distinct_covers (D : Finset V) {r d : ℕ} (lt : d < r) :
    distinctRows D r d ⊆ univ.biUnion (fun p : Fin r → Finset (Fin d) => patternRows D p) := by
  classical
  intro x hx
  obtain ⟨inRank,inj,nz⟩ := mem_filter.mp hx
  obtain ⟨dom,dim⟩ := mem_filter.mp inRank
  obtain ⟨m,hm,b,_,p,eq⟩ := basis_pattern x
  have md : m=d := hm.trans dim
  clear hm
  subst m
  have vals := Fintype.mem_piFinset.mp dom
  have big : ∃ i,2≤(p i).card :=
    nonsingleton_pattern lt p (x ∘ b) (by rwa [←eq]) (by rwa [←eq])
  refine mem_biUnion.mpr ⟨p,mem_univ _,?_⟩
  rw [patternRows,dif_pos big]
  apply mem_image.mpr
  refine ⟨x ∘ b,(constrained_mem _ _ _).mpr ⟨fun j => vals (b j),?_⟩,eq.symm⟩
  change assembly p (x ∘ b) _∈D
  rw [←eq]
  exact vals _

theorem rank_row_count (D : Finset V) (r d : ℕ) :
    (rankRows D r d).card≤Fintype.card (Fin r → Finset (Fin d))*D.card^d := by
  classical
  calc
    _ ≤ _ := (card_le_card (rank_covers D r d)).trans card_biUnion_le
    _ ≤ ∑ _ : Fin r → Finset (Fin d),D.card^d := by
      apply sum_le_sum
      intro p _
      exact card_image_le.trans (draws_card D d).le
    _ = _ := by simp

theorem distinct_row_count (D : Finset V) {r d : ℕ} (lt : d < r) {ε : ℝ} (ep : 0≤ε)
    (bound : ∀ a, ((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    ((distinctRows D r d).card:ℝ)≤Fintype.card (Fin r → Finset (Fin d))*((D.card:ℝ)^d*ε) := by
  classical
  have union := (card_le_card (distinct_covers D lt)).trans card_biUnion_le
  calc
    _ ≤ ∑ p : Fin r → Finset (Fin d),((patternRows D p).card:ℝ) := by exact_mod_cast union
    _ ≤ ∑ _ : Fin r → Finset (Fin d),(D.card:ℝ)^d*ε := by
      apply sum_le_sum
      intro p _
      unfold patternRows
      split
      · rename_i h
        exact (Nat.cast_le.mpr card_image_le).trans (by
          simpa only [Fintype.card_fin] using constrained_bound D (p h.choose) h.choose_spec bound)
      · simp only [card_empty,Nat.cast_zero]
        positivity
    _ = _ := by simp

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.tupleRank
#print axioms Green51SparseOrbitCounts.rankRows
#print axioms Green51SparseOrbitCounts.distinctRows
#print axioms Green51SparseOrbitCounts.patternRows
#print axioms Green51SparseOrbitCounts.rank_covers
#print axioms Green51SparseOrbitCounts.distinct_covers
#print axioms Green51SparseOrbitCounts.rank_row_count
#print axioms Green51SparseOrbitCounts.distinct_row_count
