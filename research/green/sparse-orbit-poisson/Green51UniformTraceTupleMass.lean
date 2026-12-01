import Green51JointTraceEvaluation

/-! # Exact and one-sided survival probabilities for tuples of trace tests -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def passing {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) : Finset (K×K) :=
  linearFibre (sampleEvaluation x) (Fintype.linearCombination F w)

theorem passing_iff {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) (u : K×K) :
    u∈passing x w ↔ ∀ i,Algebra.trace F K (u.1*(x i).1+u.2*(x i).2)=w i := by
  rw [passing,linear_fibre_mem,evaluation_iff]

theorem count_times_rank {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) :
    (passing x w).card*2^tupleRank x≤Fintype.card (K×K) := by
  rw [←evaluation_rank,passing]
  exact bounded_fibre _ _

theorem count_times_full_rank {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) (full : tupleRank x=r) :
    (passing x w).card*2^r=Fintype.card (K×K) := by
  have onto : Function.Surjective (sampleEvaluation x) := by
    rw [←LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    simp [evaluation_rank,full,Subspace.dual_finrank_eq]
  obtain ⟨p,hp⟩ := onto (Fintype.linearCombination F w)
  rw [passing,←hp]
  simpa only [evaluation_rank,full] using attained_fibre (sampleEvaluation x) p

noncomputable def passingMass {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) (n : ℕ) : ℝ :=
  (((passing x w).card:ℝ)/Fintype.card (K×K))^n

theorem passing_mass_bound {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) (n : ℕ) :
    passingMass x w n≤(1/(2:ℝ)^n)^tupleRank x := by
  have hq : 0 < (Fintype.card (K×K):ℝ) := by exact_mod_cast Fintype.card_pos (α:=K×K)
  have row : ((passing x w).card:ℝ)/Fintype.card (K×K)≤1/(2:ℝ)^tupleRank x := by
    apply (div_le_div_iff₀ hq (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast count_times_rank x w
  calc
    _ ≤ (1/(2:ℝ)^tupleRank x)^n := pow_le_pow_left₀ (by positivity) row n
    _ = _ := by simp [div_pow,←pow_mul,Nat.mul_comm]

theorem passing_mass_full {r : ℕ} (x : Fin r → K×K) (w : Fin r → F) (n : ℕ)
    (full : tupleRank x=r) : passingMass x w n=(1/(2:ℝ)^n)^r := by
  have hq : 0 < (Fintype.card (K×K):ℝ) := by exact_mod_cast Fintype.card_pos (α:=K×K)
  have row : ((passing x w).card:ℝ)/Fintype.card (K×K)=1/(2:ℝ)^r := by
    apply (div_eq_div_iff hq.ne' (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast count_times_full_rank x w full
  rw [passingMass,row]
  simp [div_pow,←pow_mul,Nat.mul_comm]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.passing
#print axioms Green51SparseOrbitCounts.passing_iff
#print axioms Green51SparseOrbitCounts.count_times_rank
#print axioms Green51SparseOrbitCounts.count_times_full_rank
#print axioms Green51SparseOrbitCounts.passingMass
#print axioms Green51SparseOrbitCounts.passing_mass_bound
#print axioms Green51SparseOrbitCounts.passing_mass_full
