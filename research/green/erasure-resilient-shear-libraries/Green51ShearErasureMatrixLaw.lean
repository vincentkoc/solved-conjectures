import Green51ErasedShearTraceCode

/-! # Exact transfer to the distance of a uniform binary generator matrix -/

open scoped Pointwise

open Green51FibreBalance Green51ShearLibraries Green51BalancedOmissions Green51SparseOrbitCounts
open Green51LabelledOmissions Green51RandomCubicWindow Green51LabelledCoverPaths
open scoped Classical

namespace Green51ShearErasureCodes

def codeDistanceAbove {s t : ℕ} (M : Fin t → Fin s → F) (d : ℕ) : Prop :=
  ∀ φ : Module.Dual F (Fin s → F),φ≠0 → d<(support M φ).card

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] {t : ℕ}

theorem uniform_erasure_law (S : Finset (K×K)) (ind : LinearIndependent F (fun j : S => j.val.1))
    (w : F) (d : ℕ) :
    event_mean (fun B : Fin t → K => ∀ D : Finset (Fin t),D.card≤d → controls S (library (erase B D)) w)=
      event_mean (fun M : Fin t → Fin S.card → F => codeDistanceAbove M d) := by
  have law := law_of_constant_fibres (shearMatrix (t:=t) S) (matrix_uniform S ind)
    (fun M => codeDistanceAbove M d)
  calc
    _ = event_mean (fun B : Fin t → K => codeDistanceAbove (shearMatrix S B) d) := by
      apply congrArg event_mean
      funext B
      exact propext (trace_distance S B d w)
    _ = _ := law

theorem physical_erasure_law {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ)
    (z : Fin n → K) (v : Fin n → Kˣ×K) (d : ℕ) :
    let S := rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v
    LinearIndependent F (fun j : S => j.val.1) →
      event_mean (fun B : Fin t → K => ∀ D : Finset (Fin t),D.card≤d → physicalLibrary (library (erase B D)) m e z v)=
        event_mean (fun M : Fin t → Fin S.card → F => codeDistanceAbove M d) := by
  dsimp only
  intro ind
  simp_rw [physical_iff hm dim]
  exact uniform_erasure_law _ ind _ _

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.codeDistanceAbove
#print axioms Green51ShearErasureCodes.uniform_erasure_law
#print axioms Green51ShearErasureCodes.physical_erasure_law
