import GowersLongLogFactorials

/-! # The entropy limit of a product of factorials -/

open Filter Finset Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def massSum {A : Type*} [Fintype A] (v : A → ℕ) : ℝ :=
  ∑ a, logMass (v a)

def factorProduct {A : Type*} [Fintype A] (v : A → ℕ) (r : ℕ) : ℕ :=
  ∏ a, ((v a)*r).factorial

theorem factorProduct_pos {A : Type*} [Fintype A] (v : A → ℕ) (r : ℕ) :
    0 < factorProduct v r := prod_pos fun _ _ => Nat.factorial_pos _

theorem centered_product {A : Type*} [Fintype A] (v : A → ℕ) :
    Tendsto (fun r : ℕ => log (factorProduct v r : ℝ)/r -
      ((∑ a, v a : ℕ):ℝ)*(log r-1)) atTop (𝓝 (massSum v)) := by
  classical
  have h := tendsto_finsetSum univ (fun a _ => centered_factorial (v a))
  apply h.congr'
  filter_upwards with r
  have nz (a : A) (_ : a ∈ (univ : Finset A)) : (((v a*r).factorial:ℕ):ℝ) ≠ 0 := by positivity
  simp only [factorProduct,Nat.cast_prod,Real.log_prod nz,Nat.cast_sum,sum_sub_distrib,sum_div,sum_mul]

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.factorProduct_pos
#print axioms Arxiv.«1609.08688».TypeClasses.centered_product
