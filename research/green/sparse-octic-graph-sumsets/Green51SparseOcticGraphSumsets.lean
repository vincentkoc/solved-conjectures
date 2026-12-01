import Green51SparseOcticPolynomials
import Green51PositiveReciprocalFibres

/-! # The limiting fraction outside all the sparse octic graph self-sumsets -/

open scoped Pointwise

open Finset Filter Polynomial Green51FibreBalance
open scoped Classical Topology

namespace Green51TwistedGraphs

noncomputable def leastGraphOmissions (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [DecidableEq K] (k : ℕ) : ℕ := sInf {n | ∃ P : Fin k → K[X], (∀ i,admissible (P i)) ∧
      (graphMisses (fun i => (P i).eval)).card = n}

theorem least_graph_omissions (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [DecidableEq K] (k : ℕ) : leastGraphOmissions K k = minimum K k :=
  congrArg sInf (polynomial_counts (K := K) k).symm

theorem graph_limit (r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)]
    (m : ℕ → ℕ) (grow : Tendsto m atTop atTop) (dim : ∀ n,Module.finrank F (K n) = m n)
    (odd : ∀ n,Odd (m n)) :
    Tendsto (fun n => (leastGraphOmissions (K n) (r+1):ℝ)/
      (((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ))) atTop (𝓝 ((1:ℝ)/2^(r+1))) := by
  simp only [least_graph_omissions]
  exact minimum_limit K r m grow dim odd

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.least_graph_omissions
#print axioms Green51TwistedGraphs.graph_limit
