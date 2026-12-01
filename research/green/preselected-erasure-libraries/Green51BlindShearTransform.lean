import Green51ShearLibraryInsurance

/-! # One fixed matrix protects all banks of shears before the sample is drawn -/

open scoped Pointwise

open Green51FibreBalance Green51ShearLibraries Green51ShearErasureCodes Green51ShortErasureBudgets
open Green51FixedErasureRedundancy
open scoped Classical

namespace Green51ShearLibraryInsurance

theorem universal_matrix (s d : ℕ) :
    ∃ A : Fin (width s d) → Bits s,
      ∀ (V : Type*) [AddCommGroup V] [Module F V] (B : Fin s → V)
        (D : Finset (Fin (width s d))),D.card ≤ d →
          Submodule.span F (Set.range (erase (fun j => syndrome B (A j)) D)) =
            Submodule.span F (Set.range B) := by
  obtain ⟨A,dist⟩ := width_feasible s d
  exact ⟨A,fun _ _ _ B D h => protected_span B dist D h⟩

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

def robust {s l : ℕ} (B : Fin s → K) (d m e : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) : Prop :=
  ∀ D : Finset (Fin s),D.card ≤ d → physicalLibrary (library (erase B D)) m e z v

theorem robust_implies {s l d m e : ℕ} {B : Fin s → K} {z : Fin l → K} {v : Fin l → Kˣ×K}
    (good : robust B d m e z v) : physicalLibrary (library B) m e z v := by
  have eq : erase B ∅ = B := by funext j;simp [erase]
  simpa only [eq] using good ∅ (by simp)

theorem blind_transform {s : ℕ} (d : ℕ) (B : Fin s → K) :
    ∃ B' : Fin (width s d) → K,∀ {l : ℕ} (m e : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K),
      robust B' d m e z v ↔ physicalLibrary (library B) m e z v := by
  obtain ⟨A,all⟩ := width_feasible s d
  refine ⟨fun j => syndrome B (A j),?_⟩
  intro l m e z v
  have eq (D : Finset (Fin (width s d))) (sm : D.card ≤ d) :
      library (erase (fun j => syndrome B (A j)) D) = library B := protected_span B all D sm
  constructor
  · intro good
    have g := good ∅ (by simp)
    rwa [eq ∅ (by simp)] at g
  · intro good D sm
    rwa [eq D sm]

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.universal_matrix
#print axioms Green51ShearLibraryInsurance.robust
#print axioms Green51ShearLibraryInsurance.robust_implies
#print axioms Green51ShearLibraryInsurance.blind_transform
