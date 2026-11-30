import Green51CarrierTrialWeights
import Green51TransitiveFlatCarriers
import Green51TransitiveFibreCount

/-! # Counting graph flats after uniformly relabelling the sampled points -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

noncomputable def tupleMotion {d : ℕ} (k : ℕ) (g : Motion d) :
    (Fin k → Cube d) ≃ (Fin k → Cube d) := Equiv.piCongrRight fun _ => g.toEquiv

theorem mem_moved {d : ℕ} (g : Motion d) (s : Finset (Cube d)) (x : Cube d) :
    x∈moved g s ↔ g.symm x∈s := by
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    exact (g.symm_apply_apply u).symm ▸ hu
  · intro hx
    exact mem_map.mpr ⟨_,hx,g.apply_symm_apply _⟩

theorem move_weight {d r k : ℕ} (a : Fin k → Cube d) (g : Motion d) (s : Carrier d r) :
    hitWeight a (g • s)=hitWeight ((tupleMotion k g).symm a) s := by
  unfold hitWeight
  rw [carrier_smul]
  have same : Disjoint (univ.image a) (moved g s.val) ↔ Disjoint (univ.image ((tupleMotion k g).symm a)) s.val := by
    rw [←clean_support,←clean_support]
    simp only [clean,Fintype.mem_piFinset,mem_compl,mem_moved]
    rfl
  by_cases h : Disjoint (univ.image a) (moved g s.val)
  · rw [if_pos h,if_pos (same.mp h)]
  · rw [if_neg h,if_neg (fun hs => h (same.mpr hs))]

noncomputable def graphCount {n r k : ℕ} (a : Fin k → Cube (n+r)) : ℝ :=
  (witnesses graph (splitTuple n r k a)).card

theorem relabel_graph {n r k : ℕ} (g : Motion (n+r)) (a : Fin k → Cube (n+r)) :
    (∑ f : Hom n r,hitWeight a (g • graphCarrier f))=graphCount ((tupleMotion k g).symm a) := by
  simp_rw [move_weight]
  exact graph_tallies _

theorem average_graph_count {n r k : ℕ} (a : Fin k → Cube (n+r)) :
    (∑ g : Motion (n+r),graphCount ((tupleMotion k g).symm a))=
      (Fintype.card (Motion (n+r)):ℝ)*((Fintype.card (Hom n r):ℝ)/(Fintype.card (Carrier (n+r) r):ℝ)*
        (tally r (univ.image a):ℝ)) := by
  letI : Nonempty (Carrier (n+r) r) := ⟨graphCarrier (0:Hom n r)⟩
  have h := subfamily_average (G:=Motion (n+r)) carriers_transitive (hitWeight a) (@graphCarrier n r)
  simpa only [relabel_graph,all_tallies] using h

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.mem_moved
#print axioms Green51AffineCountConcentration.move_weight
#print axioms Green51AffineCountConcentration.relabel_graph
#print axioms Green51AffineCountConcentration.average_graph_count
