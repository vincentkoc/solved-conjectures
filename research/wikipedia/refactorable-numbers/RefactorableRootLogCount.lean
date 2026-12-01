import RefactorableThreeAdicLayers
import RefactorableResidualHarmonic
import RefactorableRamifiedPrime

/-! A Chebyshev bound for the number of original square-refactorable roots. -/
namespace RefactorableNumber.SquareRootCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem residual_chebyshev (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y,(residualWeight*vonMangoldt) n) ≤
      (Real.log 4+4)*Y*∑ n ∈ Ioc 0 Y,residualWeight n/n := by
  rw [sum_Ioc_mul_eq_sum_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have psi := Chebyshev.psi_le_const_mul_self (x:=(Y/n:ℕ)) (by positivity)
  simp only [Chebyshev.psi,Nat.floor_natCast] at psi
  have c : 0 ≤ Real.log 4+4 := by positivity
  have cap := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) : ((Y/n:ℕ):ℝ) ≤ (Y:ℝ)/n) c
  calc
    _ ≤ residualWeight n * ((Real.log 4+4)*((Y:ℝ)/n)) :=
      mul_le_mul_of_nonneg_left (psi.trans cap) (residual_nonneg n)
    _ = _ := by ring

theorem root_logarithmic_count (Y : ℕ) (pos : 0 < Y) :
    ((roots Y).card:ℝ)*Real.log Y ≤
      (1+(Real.log 4+4))*Y*(∑ n ∈ Ioc 0 Y,residualWeight n/n) + Y*(2*Real.log 3) := by
  let R := roots Y
  let F := residualWeight*vonMangoldt
  let G : ArithmeticFunction ℝ := lambdaThree*(ζ : ArithmeticFunction ℕ)
  have sub : R ⊆ Ioc 0 Y := filter_subset _ _
  have point {a : ℕ} (ha : a∈R) : Real.log Y ≤ (Y:ℝ)*(residualWeight a/a)+(F a+G a) := by
    obtain ⟨bd,root⟩ := mem_filter.mp ha
    have ap := (mem_Ioc.mp bd).1
    have ar : 0 < (a:ℝ) := by exact_mod_cast ap
    have yr : 0 < (Y:ℝ) := by exact_mod_cast pos
    have g : residual a := (simple_factor_budget root).trans (Nat.le_succ _)
    have rwgt : residualWeight a=1 := by classical simp [residualWeight,g,ap.ne']
    have lb := Real.log_le_sub_one_of_pos (div_pos yr ar)
    rw [Real.log_div yr.ne' ar.ne'] at lb
    have ub : Real.log a ≤ F a+G a := residual_log_point root ap
    rw [rwgt,mul_one_div]
    linarith
  have gn (a : ℕ) : 0 ≤ (Y:ℝ)*(residualWeight a/a)+(F a+G a) := by
    have fn : 0 ≤ F a := by
      rw [show F=residualWeight*vonMangoldt from rfl,ArithmeticFunction.mul_apply]
      exact sum_nonneg (fun _ _ => mul_nonneg (residual_nonneg _) vonMangoldt_nonneg)
    have gg : 0 ≤ G a := by
      change 0 ≤ (lambdaThree*(ζ : ArithmeticFunction ℕ)) a
      rw [coe_mul_zeta_apply]
      exact sum_nonneg (fun _ _ => lambdaThree_nonneg _)
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (residual_nonneg _) (Nat.cast_nonneg _))) (add_nonneg fn gg)
  calc
    _ = ∑ _a ∈ R,Real.log Y := by simp [R]
    _ ≤ ∑ a ∈ R,_ := sum_le_sum (fun _ ha => point ha)
    _ ≤ ∑ a ∈ Ioc 0 Y,_ := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => gn a)
    _ = Y*(∑ a ∈ Ioc 0 Y,residualWeight a/a) + ((∑ a ∈ Ioc 0 Y,F a)+(∑ a ∈ Ioc 0 Y,G a)) := by
      rw [sum_add_distrib,sum_add_distrib,mul_sum]
    _ ≤ _ := by
      have f := residual_chebyshev Y
      have g := lambdaThree_total Y
      change (∑ a ∈ Ioc 0 Y,F a) ≤ _ at f
      change (∑ a ∈ Ioc 0 Y,G a) ≤ _ at g
      linarith only [f,g]

#print axioms RefactorableNumber.SquareRootCount.residual_chebyshev
#print axioms RefactorableNumber.SquareRootCount.root_logarithmic_count
end RefactorableNumber.SquareRootCount
