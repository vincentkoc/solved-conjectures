import CubicTensorSliceElimination
import CubicTensorKoszulCore

/-! Removing the two socle input coordinates and the scalar output from exterior multiplication. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

def exterior (i j k : Fin 4) : ℂ :=
  if i=0 ∧ j=k ∨ j=0 ∧ i=k then 1
  else if (i,j,k)=(1,2,3) then 1
  else if (i,j,k)=(2,1,3) then -1 else 0

def cutLeft (l : Axis → ℂ) (i : Axis) (j k : Fin 4) : ℂ :=
  exterior i.castSucc j k - l i * exterior 3 j k

def cutRight (l r : Axis → ℂ) (i j : Axis) (k : Fin 4) : ℂ :=
  cutLeft l i j.castSucc k - r j * cutLeft l i 3 k

theorem residual_formula (l r s : Axis → ℂ) (i j k : Axis) :
    cutRight l r i j k.succ - s k * cutRight l r i j 0 =
      residual (-s 0) (-s 1) (-l 0-r 0-s 2) (-r 1) (-r 2) (-l 1) (-l 2) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (config := { decide := true }) [cutRight,cutLeft,exterior,residual]

theorem three_substitutions {q : ℕ} (h : Presented exterior (q+3)) :
    ∃ a b c d e f g, Presented (residual a b c d e f g) q := by
  obtain ⟨l,h₁⟩ := substitute h Fin.castSucc (u:=3) (v:=0) (w:=3) (by change (1:ℂ) ≠ 0; norm_num)
  change Presented (cutLeft l) (q+2) at h₁
  obtain ⟨r,h₂⟩ := substitute (rotate h₁) Fin.castSucc (u:=3) (v:=3) (w:=0)
    (by change (1:ℂ) - l 0 * 0 ≠ 0; simp)
  change Presented (fun j k i => cutRight l r i j k) (q+1) at h₂
  obtain ⟨s,h₃⟩ := substitute (rotate h₂) Fin.succ (u:=0) (v:=0) (w:=0)
    (by change (1 - l 0 * 0) - r 0 * (0 - l 0 * 0) ≠ 0; simp)
  refine ⟨-s 0,-s 1,-l 0-r 0-s 2,-r 1,-r 2,-l 1,-l 2,?_⟩
  have h₄ := rotate h₃
  simpa only [residual_formula] using h₄

#print axioms Arxiv.«0805.3777».ExteriorRank.residual_formula
#print axioms Arxiv.«0805.3777».ExteriorRank.three_substitutions

end Arxiv.«0805.3777».ExteriorRank
