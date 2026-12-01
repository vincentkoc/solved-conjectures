import Green51BlindShearTransform

/-! # A fixed surviving prefix bounds correction under an adversarial deletion -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShearErasureCodes Green51ShearLibraries
open scoped Classical

namespace Green51ShearLibraryInsurance

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

def survivingPrefix {n : ℕ} (B : Fin n → K) (d : ℕ) : Fin (n-d) → K :=
  B ∘ (Fin.castLEEmb (Nat.sub_le n d))

theorem survives_prefix {n l m e d : ℕ} {B : Fin n → K} {z : Fin l → K} {v : Fin l → Kˣ×K}
    (good : robust B d m e z v) : physicalLibrary (library (survivingPrefix B d)) m e z v := by
  classical
  let f := Fin.castLEEmb (Nat.sub_le n d)
  let keep := univ.map f
  have size : keepᶜ.card ≤ d := by
    simp only [keep,card_compl,card_map,card_univ,Fintype.card_fin]
    omega
  have le : library (Green51ShearErasureCodes.erase B keepᶜ) ≤ library (survivingPrefix B d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases mem : j∈keep
    · obtain ⟨i,_,eq⟩ := mem_map.mp mem
      rw [Green51ShearErasureCodes.erase,if_neg (by simpa using mem : j∉keepᶜ),←eq]
      exact Submodule.subset_span ⟨i,rfl⟩
    · simp [Green51ShearErasureCodes.erase,mem]
  have small := good keepᶜ size
  intro a T incl
  obtain ⟨b,hb,hit⟩ := small a T incl
  exact ⟨b,le hb,hit⟩

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.survivingPrefix
#print axioms Green51ShearLibraryInsurance.survives_prefix
