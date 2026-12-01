import Erdos478PrescribedRootPermutations
import Erdos478ExactHighGapMarginals

/-! Exact ordinary-prime joint count law over all certified lengths. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial Finset Equiv Filter Topology FrobeniusCounts BinaryGap FirstCollision
  GapDensity SplittingDensity LowGapAction GapSieve
open scoped Classical
noncomputable section

abbrev RootPermutations := (i : Fin 14) → Perm (Fin (lengthAt i))

def jointMean (E : (Fin 14 → ℕ) → Prop) : ℝ :=
  uniform RootPermutations fun π ↦ if E (fun i ↦ pointCount (π i)) then 1 else 0

/-- The ordinary natural density of every joint event equals its probability
for independent uniform permutations of the fourteen respective degrees. -/
theorem joint_law (pit : DegreeOnePrimeIdealTheorem) (E : (Fin 14 → ℕ) → Prop) :
    Tendsto (fun X ↦ fraction X (fun p ↦ E (fun i ↦ (endpoints (lengthAt i) p).card))) atTop
      (𝓝 (jointMean E)) := by
  let s := (univ : Finset (Fin 14)).image lengthAt
  let K := FieldOf s
  let : NumberField K := ⟨⟩
  let : Normal ℚ K := SplittingField.instNormal _
  let : IsGalois ℚ K := { to_isSeparable := inferInstance,to_normal := inferInstance }
  have hk (i : Fin 14) : lengthAt i ∈ s := mem_image_of_mem _ (mem_univ i)
  have h₂ (j : ℕ) (hj : j ∈ s) : 2 ≤ j := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have := (length_conditions i).2.1
    omega
  have sp (i : Fin 14) := gap_splits (s := s) (fun j hj ↦ by have := h₂ j hj; omega) (hk i)
  let e (i : Fin 14) := rootLabels K (length_conditions i).1.pos (sp i)
  let ρ : Aut K →* RootPermutations := MonoidHom.pi fun i ↦ numberedAction K (e i)
  have onto : Function.Surjective ρ := by
    intro P
    obtain ⟨g,hg⟩ := joint_surjective K sp (fun i ↦ (e i).permCongr.symm (P i))
    refine ⟨g,funext fun i ↦ ?_⟩
    change (e i).permCongr (coordinates K i g) = P i
    have hi := congrFun hg i
    change coordinates K i g = _ at hi
    rw [hi,Equiv.apply_symm_apply]
  let observable (u : s → ℕ) := E (fun i ↦ u ⟨lengthAt i,hk i⟩)
  have hd : density s observable = jointMean E := by
    unfold jointMean
    rw [←quotient_mean ρ onto]
    unfold density
    congr 1
    funext g
    have hh : (fun i ↦ pointCount (ρ g i)) = (fun i ↦ fixedGap K (lengthAt i) g) :=
      funext fun i ↦ numbered_fixed K (e i) g
    rw [hh]
  rw [←hd]
  exact density_limit pit s h₂ observable _ 0 (fun _ _ _ ↦ Iff.rfl)

#print axioms joint_law
end
end Erdos478.DiscriminantCharacters
