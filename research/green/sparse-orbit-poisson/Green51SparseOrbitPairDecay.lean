import Green51PowerOrbitPairFractions

/-! # Translated pair-sum probabilities for growing sparse power images -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima
open scoped Classical Topology

namespace Green51SparseOrbitCounts

theorem triple_nonneg {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    (D : Finset K) (a : K) : 0≤tripleCount D a := by
  rw [triple_indicator]
  exact sum_nonneg (fun x _ => sum_nonneg (fun y _ => by split <;> norm_num))

theorem shifted_pair_limit {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)] {j : ℕ → ℕ}
    (pos : ∀ i,0 < j i) (a : (i : ℕ) → K i)
    (sparse : Tendsto (fun i => ((orbit (K i) (j i)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0))
    (large : Tendsto (fun i => Real.sqrt (Fintype.card (K i))/(orbit (K i) (j i)).card)
      atTop (𝓝 0)) :
    Tendsto (fun i => (tripleCount (orbit (K i) (j i)) (a i):ℝ)/
      ((orbit (K i) (j i)).card:ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => div_nonneg (by exact_mod_cast triple_nonneg _ _) (sq_nonneg _))
    (fun i => orbit_pair_fraction (pos i) (a i))
  simpa only [add_zero] using sparse.add large

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.triple_nonneg
#print axioms Green51SparseOrbitCounts.shifted_pair_limit
