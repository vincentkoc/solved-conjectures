import GoodmanContractiveExtrapolation
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange

/-! Lagrange extrapolation of the first coefficient magnitudes. -/
namespace GoodmanConjecture.RationalCoefficients

private theorem restrict_differences (p : ℕ) (f : ℝ → ℝ)
    (h : (fwdDiff (1 : ℝ))^[p] f=0) : Vanishing p (fun n => f n) := by
  induction p generalizing f with
  | zero => intro n; simpa using congrFun h (n : ℝ)
  | succ p ih =>
    rw [Function.iterate_succ_apply] at h
    simpa [Vanishing,fwdDiff] using ih (fwdDiff 1 f) h

private theorem distinct_nodes (p : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range p : Finset ℕ) := by
  intro i hi j hj eq
  change (i : ℝ)=(j : ℝ) at eq
  exact_mod_cast eq

noncomputable def majorant (a : ℕ → ℂ) (p : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range p) (fun i : ℕ => (i : ℝ))
    (fun i => (-1 : ℝ)^(p-1-i)*‖a i‖)

theorem majorant_node (a : ℕ → ℂ) {p i : ℕ} (hi : i < p) :
    (majorant a p).eval (i : ℝ)=(-1 : ℝ)^(p-1-i)*‖a i‖ :=
  Lagrange.eval_interpolate_at_node _ (distinct_nodes p) (Finset.mem_range.mpr hi)

theorem majorant_degree (a : ℕ → ℂ) (p : ℕ) (hp : 0 < p) :
    (majorant a p).natDegree < p := by
  by_cases h : majorant a p=0
  · simpa [h] using hp
  have hd := Lagrange.degree_interpolate_lt (fun i => (-1 : ℝ)^(p-1-i)*‖a i‖) (distinct_nodes p)
  change (majorant a p).degree < _ at hd
  rw [Polynomial.degree_eq_natDegree h,Finset.card_range] at hd
  exact_mod_cast hd

theorem lagrange_extrapolation {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ} (h : Contractive p a)
    {n : ℕ} (hn : p ≤ n+1) : ‖a n‖ ≤ (majorant a p).eval (n : ℝ) := by
  refine alternating_extrapolation p a _ h (restrict_differences p (majorant a p).eval ?_) ?_ n hn
  · exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (majorant_degree a p hp)
  · intro j hj
    rw [majorant_node a hj, ← mul_assoc, ← mul_pow]
    norm_num

#print axioms GoodmanConjecture.RationalCoefficients.majorant_node
#print axioms GoodmanConjecture.RationalCoefficients.majorant_degree
#print axioms GoodmanConjecture.RationalCoefficients.lagrange_extrapolation
end GoodmanConjecture.RationalCoefficients
