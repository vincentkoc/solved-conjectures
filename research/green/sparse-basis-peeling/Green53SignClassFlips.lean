import Green53FiniteScoreStates
import Green53SparseCharacterReadouts

/-! # Integer layer vectors and their sign-reversing involution -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset Green53SparseFrameReadings Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def vector (a : Fin m → J → ℤ) (u : J → F) (i : Fin m) : ℤ :=
  ∑ j,a i j*Green51Hadamard.sign (u j)

theorem vector_cast (a : Fin m → J → ℤ) (u : J → F) (i : Fin m) :
    (vector a u i:ℝ)=weightedScore (a i) u := by simp [vector,weightedScore,spin_as_int]

def flip (x : J → F) (j:J) : F := x j+1

theorem flip_involution : Function.Involutive (flip : (J → F) → (J → F)) := by
  intro x
  funext j
  simp [flip,add_assoc,ZModModule.add_self]

theorem vector_flip (a : Fin m → J → ℤ) (u : J → F) : vector a (flip u)= -vector a u := by
  funext i
  simp [vector,flip,Green51Hadamard.sign_add,show Green51Hadamard.sign 1 = -1 by decide,mul_neg]

noncomputable def stageVector (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (x : J → F) (k : ℕ) :=
  vector (fun i (j : layer col k) => a x i j.val) (fun j => x j.val)

noncomputable def cumulative (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (x : J → F) (k : ℕ) :=
  ∑ l∈range k, stageVector col a x l

theorem stage_cast (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (x : J → F) (k : ℕ) (i : Fin m) :
    (stageVector col a x k i:ℝ)=stageScore col a x k i := vector_cast _ _ _

theorem update_total (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (causal : earlier col a)
    (x : J → F) (k : ℕ) (u : layer col k → F) :
    cumulative col a (patch (layer col k) x u) (k+1) =
      cumulative col a x k + vector (fun i (j : layer col k) => a x i j.val) u := by
  classical
  unfold cumulative
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro l hl
    funext i
    have h := past_patch col a causal x k l (mem_range.mp hl) u i
    rw [←stage_cast,←stage_cast] at h
    exact_mod_cast h
  · funext i
    have h := stage_patch col a causal x k u i
    rw [←stage_cast] at h
    have rhs := vector_cast (fun i (j : layer col k) => a x i j.val) u i
    exact_mod_cast h.trans rhs.symm
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.vector
#print axioms Green53FiniteSigningTypes.vector_cast
#print axioms Green53FiniteSigningTypes.flip
#print axioms Green53FiniteSigningTypes.flip_involution
#print axioms Green53FiniteSigningTypes.vector_flip
#print axioms Green53FiniteSigningTypes.stageVector
#print axioms Green53FiniteSigningTypes.cumulative
#print axioms Green53FiniteSigningTypes.stage_cast
#print axioms Green53FiniteSigningTypes.update_total
