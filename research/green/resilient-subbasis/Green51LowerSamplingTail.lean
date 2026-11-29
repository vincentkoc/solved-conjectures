import Green35SidonSamplingMoments

/-! # One-sided probability estimate for disjoint sampled blocks -/

open scoped Pointwise

open Finset Real Green35SidonRounding
open scoped Classical
namespace Green51SparseReliability

variable {G I : Type*} [DecidableEq G]

theorem low_block_mass (A : Finset G) (p : G → ℝ) (hp : ∀ x∈A,p x∈Set.Icc 0 1)
    (E : Finset I) (edge : I → Finset G) (inside : ∀ e∈E,edge e⊆A)
    (dis : (E:Set I).PairwiseDisjoint edge) (j : ℕ) :
    expect A p (fun B => if groupCount E edge B < j then 1 else 0) ≤
      exp ((j:ℝ)-(∑ e∈E,∏ x∈edge e,p x)/2) := by
  classical
  have compare (B : Finset G) : (if groupCount E edge B<j then (1:ℝ) else 0) ≤
      exp ((-1)*(groupCount E edge B:ℝ)+j) := by
    split_ifs with h
    · apply Real.one_le_exp_iff.mpr
      have cast : (groupCount E edge B:ℝ) ≤ j := by exact_mod_cast h.le
      linarith
    · exact (Real.exp_pos _).le
  have first := expect_mono hp (fun B _ => compare B)
  have result := first.trans (matching_mgf A p hp E edge inside dis (-1) j)
  refine result.trans (Real.exp_le_exp.mpr ?_)
  have positive : 0 ≤ ∑ e∈E,∏ x∈edge e,p x := by
    exact sum_nonneg fun e he => prod_nonneg fun x hx => (hp x (inside e he hx)).1
  have up : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have e : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  nlinarith only [mul_nonneg positive (sub_nonneg.mpr e)]

end Green51SparseReliability

#print axioms Green51SparseReliability.low_block_mass
