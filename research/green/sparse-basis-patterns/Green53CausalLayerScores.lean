import Green53AdaptiveColourLayers

/-! # A causal matrix on coordinate layers -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def layer (col : J → ℕ) (k : ℕ) := univ.filter fun j => col j=k

def earlier (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) : Prop :=
  ∀ x y i j, (∀ h, col h < col j → x h=y h) → a x i j=a y i j

noncomputable def stageScore (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (x : J → F) (k : ℕ) (i : Fin m) :=
  weightedScore (fun j : layer col k => a x i j.val) (fun j => x j.val)

noncomputable def prefixWords (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (D k : ℕ) : Finset (J → F) :=
  univ.filter fun x => ∀ l < k, ∀ i, |stageScore col a x l i| ≤ D

theorem stage_patch (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (causal : earlier col a)
    (x : J → F) (k : ℕ) (u : layer col k → F) (i : Fin m) :
    stageScore col a (patch (layer col k) x u) k i =
    weightedScore (fun j : layer col k => a x i j.val) u := by
  classical
  unfold stageScore weightedScore
  apply sum_congr rfl
  intro j _
  have same : a (patch (layer col k) x u) i j.val = a x i j.val := by
    apply causal
    intro h low
    have lvl : col j.val=k := (mem_filter.mp j.property).2
    have ne : col h≠k := by omega
    simp [patch,layer,ne]
  simp [same,patch,j.property]

theorem past_patch (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (causal : earlier col a)
    (x : J → F) (k l : ℕ) (lt : l < k) (u : layer col k → F) (i : Fin m) :
    stageScore col a (patch (layer col k) x u) l i=stageScore col a x l i := by
  classical
  unfold stageScore weightedScore
  apply sum_congr rfl
  intro j _
  have lvl : col j.val=l := (mem_filter.mp j.property).2
  have away : j.val∉layer col k := by simp [layer,lvl,lt.ne]
  have same : a (patch (layer col k) x u) i j.val = a x i j.val := by
    apply causal
    intro h low
    have ne : col h≠k := by omega
    simp [patch,layer,ne]
  simp [same,patch,away]
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.layer
#print axioms Green53SparseFrameReadings.earlier
#print axioms Green53SparseFrameReadings.stageScore
#print axioms Green53SparseFrameReadings.prefixWords
#print axioms Green53SparseFrameReadings.stage_patch
#print axioms Green53SparseFrameReadings.past_patch
