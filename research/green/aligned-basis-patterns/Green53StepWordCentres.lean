import Green53ColumnTwinChart

/-! # Nested sign rows which isolate each coordinate block -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {r n : ℕ}

def stepCentre (i : Fin (r+1)) (v : Fin (r+1) × Fin n) : F := if v.1 < i then 1 else 0

noncomputable def blockScore (x : Fin (r+1) × Fin n → F) (j : Fin (r+1)) : ℝ :=
  ∑ k, spin (x (j,k))

theorem step_expansion (i : Fin (r+1)) (x : Fin (r+1) × Fin n → F) :
    rowScore (stepCentre i) x = ∑ j, (if j < i then (-1:ℝ) else 1)*blockScore x j := by
  classical
  rw [rowScore,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have one : spin (1:F) = -1 := by norm_num [spin]
  have zero : spin (0:F) = 1 := by norm_num [spin]
  by_cases h : j < i <;> simp [stepCentre,blockScore,h,one,zero]

theorem step_difference (i : Fin r) (x : Fin (r+1) × Fin n → F) :
    rowScore (stepCentre i.castSucc) x-rowScore (stepCentre i.succ) x = 2*blockScore x i.castSucc := by
  classical
  rw [step_expansion,step_expansion,←sum_sub_distrib]
  have diff (j : Fin (r+1)) : ((if j < i.castSucc then (-1:ℝ) else 1)*blockScore x j -
      (if j < i.succ then (-1:ℝ) else 1)*blockScore x j) =
      if j=i.castSucc then 2*blockScore x i.castSucc else 0 := by
    by_cases h : j=i.castSucc
    · subst j; simp; ring
    · have hc : j < i.castSucc ↔ j < i.succ := by
        change j.val < i.val ↔ j.val < i.val+1
        have distinct : j.val≠i.val := fun z => h (Fin.ext z)
        omega
      by_cases less : j < i.succ  <;> simp [hc,h,less]
  simp only [diff,sum_ite_eq',mem_univ,if_true]

theorem last_difference (x : Fin (r+1) × Fin n → F) :
    rowScore (stepCentre 0) x+rowScore (stepCentre (Fin.last r)) x = 2*blockScore x (Fin.last r) := by
  classical
  rw [step_expansion,step_expansion,←sum_add_distrib]
  have both (j : Fin (r+1)) : ((if j < (0:Fin (r+1)) then (-1:ℝ) else 1)*blockScore x j+
      (if j < Fin.last r then (-1:ℝ) else 1)*blockScore x j) =
      if j=Fin.last r then 2*blockScore x (Fin.last r) else 0 := by
    by_cases h : j=Fin.last r
    · subst j; simp; ring
    · have lt : j < Fin.last r := lt_of_le_of_ne (Fin.le_last j) h
      simp [h,lt]
  simp only [both,sum_ite_eq',mem_univ,if_true]
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.stepCentre
#print axioms Green53AlignedGaussianWindows.blockScore
#print axioms Green53AlignedGaussianWindows.step_expansion
#print axioms Green53AlignedGaussianWindows.step_difference
#print axioms Green53AlignedGaussianWindows.last_difference
