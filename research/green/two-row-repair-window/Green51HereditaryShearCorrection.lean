import Green51NecessaryShearRank
import Green51PhysicalOneRowRepair

/-! # Exact independent-coordinate criterion and monotonicity under additional graphs -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51RandomCubicWindow Green51PowerOrbitOptima Green51AdaptiveShearRepair
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem independent_excludes_weak (H : Finset K) (S : Finset (K×K))
    (ind : LinearIndependent F (fun i : S => i.val.1)) : ¬weakProjection H univ S := by
  rintro ⟨r,_,x,mem,live⟩
  obtain ⟨draw,low⟩ := mem_filter.mp mem
  have inj := ((distinct_draws_mem _ _).mp draw).2
  let f : Fin r → S := fun i => ⟨x i,live ((tuple_mem _ _).mpr ⟨i,rfl⟩)⟩
  have unique : Function.Injective f := fun i j h => inj (congrArg Subtype.val h)
  have lind : LinearIndependent F (Prod.fst ∘ x) := ind.comp f unique
  have full : tupleRank (Prod.fst ∘ x)=r := by
    simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card lind
  exact (Nat.ne_of_lt low) full

theorem shatters_iff_independent {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) :
    let S := rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v
    shatters m e z v ↔ LinearIndependent F (fun j : S => j.val.1) := by
  dsimp only
  refine ⟨necessary_rank hm dim z e v,fun ind => shatters_of_rank hm dim e z v ?_⟩
  exact independent_excludes_weak _ _ ind

theorem shatters_extension {m n l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (s : Fin n → Fin l) (v : Fin l → Kˣ×K) (z : Fin n → K) (z' : Fin l → K)
    (good : shatters m e z (v ∘ s)) : shatters m e z' v := by
  let D := cells K (2^(e+m)-3)
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels D w (v ∘ s)
  let T := rowLabels D w v
  have sub : T ⊆ S := by
    intro p hp
    have old := (row_label_test _ _ _ _).mp hp
    exact (row_label_test _ _ _ _).mpr ⟨old.1,fun i => old.2 (s i)⟩
  let f : T → S := fun p => ⟨p.val,sub p.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : S => x.val) h)
  apply (shatters_iff_independent hm dim z' e v).mpr
  exact ((shatters_iff_independent hm dim z e (v ∘ s)).mp good).comp f inj

end Green51RepairCapacity

#print axioms Green51RepairCapacity.independent_excludes_weak
#print axioms Green51RepairCapacity.shatters_iff_independent
#print axioms Green51RepairCapacity.shatters_extension
