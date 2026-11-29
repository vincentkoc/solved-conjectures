import Green53MatchedRowsLimit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exponential count of directions near any one chart antipode -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts
open scoped Classical
variable {n:ℕ}

noncomputable def zeroDigits (v:V (Fin n)) : ℕ := (univ.filter (fun j=>v j=0)).card

theorem tilted_sum (t:ℝ) : ∑ v:V (Fin n),t^(zeroDigits v)=(1+t)^n := by
  classical
  let f (j:Fin n) (z:F) : ℝ := if z=0 then t else 1
  have pr (v:V (Fin n)) : t^zeroDigits v=∏ j,f j (v j) := by
    simp [zeroDigits,f,prod_ite,prod_const]
  have two (j:Fin n) : ∑ z:F,f j z=1+t := by
    have all : (univ:Finset F)={0,1} := by decide
    simp [all,f,add_comm]
  simp_rw [pr]
  rw [←Fintype.prod_sum]
  simp [two]

theorem small_digits {M δ:ℝ} (mn:0≤M) :
    ((univ.filter (fun v:V (Fin n)=>(zeroDigits v:ℝ)≤δ*n)).card:ℝ) ≤
      Real.exp (M*δ*n)*(1+Real.exp (-M))^n := by
  classical
  let S := univ.filter (fun v:V (Fin n)=>(zeroDigits v:ℝ)≤δ*n)
  let t:=Real.exp (-M)
  have pos : 0<t := exp_pos _
  have one (v:V (Fin n)) (hv:v∈S) : 1 ≤ exp (M*δ*n)*t^zeroDigits v := by
    have h := (mem_filter.mp hv).2
    calc
      (1:ℝ) = exp 0 := exp_zero.symm
      _ ≤ exp (M*δ*n+(zeroDigits v:ℝ)*(-M)) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h mn])
      _ = _ := by rw [exp_add,exp_nat_mul]
  calc
    _ = ∑ _v∈S,(1:ℝ) := by simp [S]
    _ ≤ ∑ v∈S,exp (M*δ*n)*t^zeroDigits v := sum_le_sum one
    _ ≤ ∑ v:V (Fin n),exp (M*δ*n)*t^zeroDigits v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)
    _ = _ := by rw [←mul_sum,tilted_sum]

theorem chart_small_digits (b:V (Fin n)≃ₗ[F]V (Fin n)) {M δ:ℝ} (mn:0≤M) :
    ((univ.filter (fun y:V (Fin n)=>(zeroDigits (b y):ℝ)≤δ*n)).card:ℝ) ≤
      Real.exp (M*δ*n)*(1+Real.exp (-M))^n := by
  have eq : (univ.filter (fun y:V (Fin n)=>(zeroDigits (b y):ℝ)≤δ*n)).card =
      (univ.filter (fun v:V (Fin n)=>(zeroDigits v:ℝ)≤δ*n)).card := by
    apply card_bij' (fun y _=>b y) (fun v _=>b.symm v) <;> simp
  rw [eq]
  exact small_digits mn
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.zeroDigits
#print axioms Green53DirectionalPairs.tilted_sum
#print axioms Green53DirectionalPairs.small_digits
#print axioms Green53DirectionalPairs.chart_small_digits
