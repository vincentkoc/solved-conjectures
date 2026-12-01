import Green51ShearErasureDistance

/-! # Trace-code distance for corrections after observing erased generators -/

open scoped Pointwise

open Green51RandomCubicWindow
open Finset Green51FibreBalance Green51ShearLibraries Green51SparseOrbitCounts Green51AdaptiveShearRepair
open scoped Classical

namespace Green51ShearErasureCodes

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] {t : ℕ}

theorem mapped_erasures (S : Finset (K×K)) (B : Fin t → K) (D : Finset (Fin t)) :
    (library (erase B D)).map (listed S)=Submodule.span F (Set.range (erase (fun j => listed S (B j)) D)) := by
  classical
  rw [library,Submodule.map_span,←Set.range_comp]
  congr 2
  funext j
  by_cases h : j∈D <;> simp [erase,Function.comp_def,h]

theorem trace_distance (S : Finset (K×K)) (B : Fin t → K) (d : ℕ) (w : F) :
    (∀ D : Finset (Fin t),D.card≤d → controls S (library (erase B D)) w) ↔
      ∀ φ : Module.Dual F (Fin S.card → F),φ≠0 → d<(support (fun j => listed S (B j)) φ).card := by
  simp_rw [image_criterion,mapped_erasures]
  exact survives_iff _ _

theorem physical_distance {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K) (B : Fin t → K) (d : ℕ) :
    let S := Green51LabelledOmissions.rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v
    (∀ D : Finset (Fin t),D.card≤d → physicalLibrary (library (erase B D)) m e z v) ↔
      ∀ φ : Module.Dual F (Fin S.card → F),φ≠0 → d<(support (fun j => listed S (B j)) φ).card := by
  dsimp only
  simp_rw [physical_iff hm dim]
  exact trace_distance _ _ _ _

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.mapped_erasures
#print axioms Green51ShearErasureCodes.trace_distance
#print axioms Green51ShearErasureCodes.physical_distance
