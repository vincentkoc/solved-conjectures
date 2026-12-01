import Green51TriangularPlaneShear

/-! # Seed direction targets and successive safe extensions -/

open scoped Pointwise

open Finset Green51LineProjection Green51MaskLift
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K I : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Field K]
  [DecidableEq K] [Fintype K] [Fintype I]

def labels (lab : I → H) (s : I ↪ K) (D : Finset (H × (K × K))) (i : I) : Finset (H × K) :=
  (badEnds lab s D).image fun u => project (s i) (origin lab u i)

def zone (lab : I → H) (s : I ↪ K) (D : Finset (H × (K × K))) (i : I) :
    Finset (H × (K × K)) := Dᶜ.filter fun z => project (s i) z ∈ labels lab s D i

theorem label_count (lab : I → H) (s : I ↪ K) (D : Finset (H × (K × K))) (i : I) :
    (labels lab s D i).card ≤ D.card*(Fintype.card I)^2 :=
  card_image_le.trans (end_budget lab s D)

theorem zone_complete (lab : I → H) (s : I ↪ K) (D W : Finset (H × (K × K)))
    (cover : ∀ h : H,∃ i j : I,i≠j ∧ lab i+lab j=h)
    (inc : system lab s \ badEnds lab s D ⊆ W) (safe : Disjoint (W+W) D)
    (added : ∀ i : I,zone lab s D i ⊆ W+W) : W+W=Dᶜ := by
  classical
  apply Subset.antisymm (fun z hz => mem_compl.mpr (disjoint_left.mp safe hz))
  intro z hz
  rcases missing_lines lab s D cover z with prior|next
  · exact add_subset_add inc inc prior
  · obtain ⟨u,hu,i,x,rfl⟩ := next
    apply added i
    apply mem_filter.mpr
    refine ⟨hz, mem_image.mpr ⟨u,hu,?_⟩⟩
    exact (shear_graph (s i) x (origin lab u i)).symm

theorem series_extension {V E : Type*} [AddCommGroup V] [DecidableEq V] [DecidableEq E]
    (D T : Finset V) (S : Finset E) (Z : E → Finset V) (L : ℕ)
    (clean : Disjoint (T+T) D)
    (step : ∀ i ∈ S,∀ B : Finset V,Disjoint (B+B) D → B.card+L ≤ T.card+S.card*L →
      ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card+L ∧ Disjoint (C+C) D ∧ Z i ⊆ C+C) :
    ∃ W : Finset V,T ⊆ W ∧ W.card ≤ T.card+S.card*L ∧ Disjoint (W+W) D ∧
      ∀ i ∈ S,Z i ⊆ W+W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,by simp,clean,by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul] at step ⊢
    obtain ⟨B,tb,bc,bb,each⟩ := ih (fun j hj C good bound =>
      step j (mem_insert_of_mem hj) C good (by omega))
    obtain ⟨W,bw,wc,ww,here⟩ := step i (mem_insert_self ..) B bb (by omega)
    refine ⟨W,tb.trans bw,by omega,ww,?_⟩
    intro j hj;rcases mem_insert.mp hj with rfl|old
    · exact here
    · exact (each j old).trans (add_subset_add bw bw)

end Green51SharedLines

#print axioms Green51SharedLines.label_count
#print axioms Green51SharedLines.zone_complete
#print axioms Green51SharedLines.series_extension
