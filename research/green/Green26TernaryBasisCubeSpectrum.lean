import FormalConjectures.GreensOpenProblems.«26»
import Green26TwoCubeSumsetCard

/-! # Collision and expansion statements for the canonical ternary cubes -/

open Finset Green26RowKernelGeometry Green26TernarySupportMatching Green26MixedCubeEnergy
  Green26SecondEnergySupport Green26SharpEnergySpectrum Green26OrderedCubeCollisions
open scoped Classical Pointwise

namespace Green26TernaryBasisCubeSpectrum

theorem image_standard {n : ℕ} (φ : Frame (Fin n)) :
    (cube φ : Set (𝔽₃ n)) = φ '' Green26.StandardCube n := by
  ext x
  simp [cube,standard,Green26.StandardCube]

theorem canonical {n : ℕ} {A B : Set (𝔽₃ n)} (hA : Green26.IsCube A) (hB : Green26.IsCube B) :
    ∃ φ ψ : Frame (Fin n), (cube φ : Set (𝔽₃ n)) = A ∧ (cube ψ : Set (𝔽₃ n)) = B ∧
      (A.toFinset.addEnergy B.toFinset = 6^n ↔ Monomial (φ.trans ψ.symm)) ∧
      (¬ Monomial (φ.trans ψ.symm) → 18 * A.toFinset.addEnergy B.toFinset ≤ 17 * 6^n) ∧
      (18 * A.toFinset.addEnergy B.toFinset = 17 * 6^n ↔ OneExtra (φ.trans ψ.symm)) := by
  obtain ⟨φ,rfl⟩ := hA
  obtain ⟨ψ,rfl⟩ := hB
  refine ⟨φ,ψ,image_standard _,image_standard _,?_⟩
  rw [← image_standard φ,← image_standard ψ]
  simp only [Finset.toFinset_coe,physical_energy]
  exact ⟨by simpa using maximum_iff (φ.trans ψ.symm),fun hn => by simpa using second_bound _ hn,
    by simpa using second_iff (φ.trans ψ.symm)⟩

theorem attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Set (𝔽₃ n), Green26.IsCube A ∧ Green26.IsCube B ∧
      A.toFinset.addEnergy B.toFinset = 34 * 6^(n-2) := by
  obtain ⟨φ,_,he⟩ := second_attained (ι := Fin n) (by simpa using hn)
  let ψ : Frame (Fin n) := LinearEquiv.refl _ _
  refine ⟨cube φ,cube ψ,⟨φ,image_standard _⟩,⟨ψ,image_standard _⟩,?_⟩
  simp only [Finset.toFinset_coe,physical_energy]
  simpa [ψ] using he

theorem support {n : ℕ} (hn : 0 < n) {A B : Set (𝔽₃ n)}
    (hA : Green26.IsCube A) (hB : Green26.IsCube B) :
    18 * 16^n ≤ (A+B).ncard * (17 * 6^n) := by
  obtain ⟨φ,rfl⟩ := hA
  obtain ⟨ψ,rfl⟩ := hB
  rw [← image_standard φ,← image_standard ψ,← Finset.coe_add,Set.ncard_coe_finset]
  simpa using Green26TwoCubeSumsetCard.positive_dim_support φ ψ (by simpa using hn)

end Green26TernaryBasisCubeSpectrum

#print axioms Green26TernaryBasisCubeSpectrum.image_standard
#print axioms Green26TernaryBasisCubeSpectrum.canonical
#print axioms Green26TernaryBasisCubeSpectrum.attained
#print axioms Green26TernaryBasisCubeSpectrum.support
