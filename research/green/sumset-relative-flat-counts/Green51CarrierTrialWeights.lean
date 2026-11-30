import Green51AffineCarrierAction
import Green51GraphSubfamilyCounts

/-! # Counting a graph subfamily and all affine carriers on the same sample -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

noncomputable def hitWeight {d r k : ℕ} (a : Fin k → Cube d) (s : Carrier d r) : ℝ :=
  if Disjoint (univ.image a) s.1 then 1 else 0

noncomputable def graphCarrier {n r : ℕ} (f : Hom n r) : Carrier (n+r) r :=
  ⟨pulled f,mem_family.mpr ⟨graphQuot f,split_onto f,0,rfl⟩⟩

theorem all_tallies {d r k : ℕ} (a : Fin k → Cube d) :
    ∑ s : Carrier d r,hitWeight a s=(tally r (univ.image a):ℝ) := by
  let w := fun S : Finset (Cube d) => if Disjoint (univ.image a) S then (1:ℝ) else 0
  calc
    _ = ∑ S : Carrier d r,w S.1 := rfl
    _ = ∑ S∈flatFamily d r,w S := (flatFamily d r).sum_coe_sort w
    _ = _ := by
      dsimp [w]
      rw [←sum_filter]
      simp [tally,survivors]

theorem graph_points {n r : ℕ} (f : Hom n r) (x : Cube (n+r)) :
    x∈pulled f ↔ split n r x∈graph f := by
  simp only [pulled,fibre,mem_filter,mem_univ,true_and,graph_nodes]
  exact sub_eq_zero

theorem graph_clean {n r k : ℕ} (a : Fin k → Cube (n+r)) (f : Hom n r) :
    Disjoint (univ.image a) (pulled f) ↔ splitTuple n r k a∈clean k (graph f) := by
  rw [←clean_support]
  simp only [clean,Fintype.mem_piFinset,mem_compl,graph_points]
  rfl

theorem graph_tallies {n r k : ℕ} (a : Fin k → Cube (n+r)) :
    ∑ f : Hom n r,hitWeight a (graphCarrier f)=((witnesses graph (splitTuple n r k a)).card:ℝ) := by
  calc
    _ = ∑ f : Hom n r,if splitTuple n r k a∈clean k (graph f) then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro f _
      change (if Disjoint _ (pulled f) then (1:ℝ) else 0)=_
      by_cases h : Disjoint (univ.image a) (pulled f)
      · exact (if_pos h).trans (if_pos ((graph_clean a f).mp h)).symm
      · exact (if_neg h).trans (if_neg ((graph_clean a f).not.mp h)).symm
    _ = _ := by rw [←sum_filter];simp [witnesses]

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.all_tallies
#print axioms Green51AffineCountConcentration.graph_points
#print axioms Green51AffineCountConcentration.graph_clean
#print axioms Green51AffineCountConcentration.graph_tallies
