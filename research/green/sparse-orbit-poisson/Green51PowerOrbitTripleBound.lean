import Green51ShiftedOrbitTripleCounts

/-! # A uniform bound for translated triples in the power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerOrbitOptima
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem shifted_triple_bound {j : ℕ} (pj : 0 < j) (a : K) :
    (Fintype.card K : ℝ)*(tripleCount (orbit K j) a:ℝ) ≤
      ((orbit K j).card:ℝ)^3+Real.sqrt (Fintype.card K)*((orbit K j).card*Fintype.card K) := by
  classical
  let H := orbit K j
  let v := fun c : K => (spectrum H c:ℝ)
  let f := fun c : K => v c^3*(additive (a*c):ℝ)
  have exactCount : (Fintype.card K : ℝ)*(tripleCount H a:ℝ)=∑ c : K,f c := by
    dsimp only [f,v]
    exact_mod_cast triple_identity H a
  have energy : (∑ c : K,v c^2)=(H.card:ℝ)*Fintype.card K := by
    dsimp only [v]
    exact_mod_cast spectrum_energy H
  have zero : f 0=(H.card:ℝ)^3 := by
    simp [f,v,spectrum,additive,sign_zero]
  have term (c : K) (hc : c∈(univ : Finset K).erase 0) :
      f c≤Real.sqrt (Fintype.card K)*v c^2 := by
    have hv : |v c|≤Real.sqrt (Fintype.card K) := orbit_fourier pj c (mem_erase.mp hc).1
    have unit : |(additive (a*c):ℝ)|=1 := by
      by_cases eq : Algebra.trace F K (a*c)=0 <;> simp [additive,sign,eq]
    calc
      f c ≤ |f c| := le_abs_self _
      _ = |v c| * v c^2 := by
        dsimp only [f]
        rw [abs_mul,abs_pow,unit,mul_one,show |v c|^3=|v c| * |v c|^2 by ring,sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  have drop : ∑ c∈(univ : Finset K).erase 0,v c^2 ≤ ∑ c : K,v c^2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; exact sq_nonneg _)
  calc
    _ = ∑ c : K,f c := exactCount
    _ = ∑ c∈(univ : Finset K).erase 0,f c + f 0 := (sum_erase_add _ _ (mem_univ (0:K))).symm
    _ ≤ (∑ c∈(univ : Finset K).erase 0,Real.sqrt (Fintype.card K)*v c^2)+(H.card:ℝ)^3 :=
      add_le_add (sum_le_sum term) zero.le
    _ ≤ _ := by
      rw [←mul_sum,add_comm,←energy]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left drop (Real.sqrt_nonneg _))

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.shifted_triple_bound
