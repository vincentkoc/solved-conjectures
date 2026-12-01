import Green51ShortSyndromeConstructions
import Green51TraceHammingBallMass

/-! # Minimum distance of the kernel of a binary syndrome map -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShearErasureCodes
open scoped Classical BigOperators

namespace Green51ShortErasureBudgets

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def syndrome (H : Fin n → V) : (Fin n → F) →ₗ[F] V :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight (H i)

theorem syndrome_word (H : Fin n → V) (D : Finset (Fin n)) :
    syndrome H ((wordSet n).symm D)=∑ j∈D,H j := by
  classical
  calc
    _ = ∑ j : Fin n,(if j∈D then (1:F) else 0) • H j := by
      simp [syndrome,wordSet,LinearMap.sum_apply]
    _ = _ := by simp [ite_smul,←Finset.sum_filter]

theorem word_empty (x : Fin n → F) : wordSet n x=∅ ↔ x=0 := by
  classical
  have h : wordSet n (0 : Fin n → F)=∅ := by simp [wordSet]
  rw [←h,Equiv.apply_eq_iff_eq]

theorem detects_ker (H : Fin n → V) (d : ℕ) :
    detects H d ↔ ∀ x∈LinearMap.ker (syndrome H), x≠0 → d<(wordSet n x).card := by
  classical
  constructor
  · intro good x hx non
    by_contra! small
    have fail := good (wordSet n x) (Finset.nonempty_iff_ne_empty.mpr (mt (word_empty x).mp non)) small
    apply fail
    rw [←syndrome_word,Equiv.symm_apply_apply]
    exact hx
  · intro dist D ne small vanishes
    let x := (wordSet n).symm D
    have hx : x∈LinearMap.ker (syndrome H) := (syndrome_word H D).trans vanishes
    have supp : wordSet n x=D := Equiv.apply_symm_apply _ _
    have non : x≠0 := fun h => ne.ne_empty (supp.symm.trans ((word_empty x).mpr h))
    have bound := dist x hx non
    rw [supp] at bound
    omega

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.syndrome
#print axioms Green51ShortErasureBudgets.syndrome_word
#print axioms Green51ShortErasureBudgets.word_empty
#print axioms Green51ShortErasureBudgets.detects_ker
