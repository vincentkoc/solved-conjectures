import Green51SparseTraceMomentBounds

/-! # Vanishing contributions from lower-rank classes at critical scaling -/

open scoped Pointwise

open Finset Filter Green51FibreBalance
open scoped Classical Topology

namespace Green51SparseOrbitCounts

theorem full_comparison {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    (D : Finset (K×K)) (r n : ℕ) :
    (D.card*rate n)^r-(∑ d∈range r,(patternCount r d:ℝ)*(D.card:ℝ)^d)*(rate n)^r≤
      fullMass D n r ∧ fullMass D n r≤(D.card*rate n)^r := by
  obtain ⟨up,low⟩ := rank_card_sandwich D r
  have hlow : (D.card:ℝ)^r≤((rankRows D r r).card:ℝ)+
      ∑ d∈range r,(patternCount r d:ℝ)*(D.card:ℝ)^d := by exact_mod_cast low
  have hup : ((rankRows D r r).card:ℝ)≤(D.card:ℝ)^r := by exact_mod_cast up
  have h : 0≤(rate n)^r := by unfold rate; positivity
  rw [mul_pow,fullMass]
  obtain hlo := mul_le_mul_of_nonneg_right hlow h
  rw [add_mul] at hlo
  exact ⟨by linarith,mul_le_mul_of_nonneg_right hup h⟩

theorem lower_rank_error {m a : ℕ → ℝ} {lam : ℝ}
    (scale : Tendsto (fun i => m i*a i) atTop (𝓝 lam)) (vanish : Tendsto a atTop (𝓝 0))
    (r : ℕ) :
    Tendsto (fun i => (∑ d∈range r,(patternCount r d:ℝ)*(m i)^d)*(a i)^r) atTop (𝓝 0) := by
  have term (d : ℕ) (hd : d∈range r) :
      Tendsto (fun i => (patternCount r d:ℝ)*(m i)^d*(a i)^r) atTop (𝓝 0) := by
    have less := mem_range.mp hd
    have pos : r-d≠0 := by omega
    have id (i : ℕ) : (patternCount r d:ℝ)*(m i)^d*(a i)^r =
        (patternCount r d:ℝ)*(m i*a i)^d*(a i)^(r-d) := by
      rw [mul_pow,show (a i)^r=(a i)^d*(a i)^(r-d) by rw [←pow_add];congr 1;omega]
      ring
    simp_rw [id]
    simpa [zero_pow pos] using ((scale.pow d).const_mul (patternCount r d:ℝ)).mul (vanish.pow (r-d))
  simpa only [sum_mul,sum_const_zero] using tendsto_finsetSum (range r) term

theorem sparse_rank_error {m e : ℕ → ℝ} {lam : ℝ} (scale : Tendsto m atTop (𝓝 lam))
    (vanish : Tendsto e atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun i => ∑ d∈range r,(patternCount r d:ℝ)*(m i)^d*e i) atTop (𝓝 0) := by
  have term (d : ℕ) :
      Tendsto (fun i => (patternCount r d:ℝ)*(m i)^d*e i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((scale.pow d).const_mul (patternCount r d:ℝ)).mul vanish
  simpa only [sum_const_zero] using tendsto_finsetSum (range r) (fun d _ => term d)

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.full_comparison
#print axioms Green51SparseOrbitCounts.lower_rank_error
#print axioms Green51SparseOrbitCounts.sparse_rank_error
