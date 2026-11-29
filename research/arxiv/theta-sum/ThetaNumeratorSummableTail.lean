import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Sqrt

/-! Summable reciprocal-square-root increments control the late dyadic levels of a single column. -/
namespace Arxiv.«2501.03234».ThetaNumeratorSummableTail
open Finset Real

private theorem step {i : ℕ} (hi : 0 < i) :
    1/(((i:ℝ)+1)*sqrt ((i:ℝ)+1))≤2*(1/sqrt (i:ℝ)-1/sqrt ((i:ℝ)+1)) := by
  let x := sqrt (i:ℝ)
  let y := sqrt ((i:ℝ)+1)
  have hx : 0<x := sqrt_pos.mpr (Nat.cast_pos.mpr hi)
  have hy : 0<y := by dsimp [y];positivity
  have h₁ : 0<(i:ℝ)+1 := by positivity
  have hxy : x≤y := sqrt_le_sqrt (by linarith)
  have hx₂ : x^2=(i:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hy₂ : y^2=(i:ℝ)+1 := sq_sqrt h₁.le
  have he : (x+y)*(y-x)=1 := by nlinarith only [hx₂,hy₂]
  have hab : x*(x+y)≤2*((i:ℝ)+1) := by
    have hmul := mul_le_mul hxy (add_le_add_left hxy y) (add_nonneg hx.le hy.le) hy.le
    nlinarith only [hmul,hy₂]
  have h := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hxy)
  rw [mul_assoc x,he,mul_one] at h
  change 1/(((i:ℝ)+1)*y)≤2*(1/x-1/y)
  field_simp
  nlinarith only [h]

theorem tail {T n : ℕ} (hT : 0<T) :
    ∑ i∈Ico T n,1/(((i:ℝ)+1)*sqrt ((i:ℝ)+1))≤2/sqrt T := by
  by_cases hn : T≤n
  · let f := fun j : ℕ => 1/sqrt (j:ℝ)
    have h := sum_le_sum (s:=Ico T n) (fun i hi => step (hT.trans_le (mem_Ico.mp hi).1))
    have h' : (∑ i∈Ico T n,1/(((i:ℝ)+1)*sqrt ((i:ℝ)+1)))≤∑ i∈Ico T n,2*(f i-f (i+1)) := by
      simpa only [f,Nat.cast_add,Nat.cast_one] using h
    rw [←mul_sum,sum_Ico_eq_sub (fun i => f i-f (i+1)) hn,sum_range_sub',sum_range_sub'] at h'
    have hf : 0≤f n := by dsimp [f];positivity
    calc _ ≤ 2*f T := by linarith only [h',hf]
         _ = _ := by dsimp [f];ring
  · rw [Ico_eq_empty_of_le (by omega),sum_empty];positivity

#print axioms tail
end Arxiv.«2501.03234».ThetaNumeratorSummableTail
