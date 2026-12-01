import Green42FiniteToeplitzCertificate

/-! Positive-definite samples of finite bandwidth obey the tent bound at every lag. -/

open Finset Filter Green42DiagonalAverages Green42FiniteToeplitzCertificate
open scoped Topology

namespace Green42SampledKernelStability

theorem bound (a : ℕ → ℝ) (ha : a 0=1) (N j : ℕ) (hN : 0<N) (hj : j ≤ N)
    (off : ∀ i, N ≤ i → a i=0) (psd : ∀ L, (matrix a L).PosSemidef) :
    let q := row a N/N
    0 ≤ q ∧ q ≤ 1 ∧
      |a j-((N-j:ℕ):ℝ)/N| ≤ Real.sqrt (q*(1-q))/2+2*(1-q) := by
  let q (r : ℕ) := square a (N+r)/N/(N+r:ℕ)
  let c (r : ℕ) := ((N+r-j:ℕ):ℝ)*a j/(N+r:ℕ)
  let t : ℝ := ((N-j:ℕ):ℝ)/N
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  have b (r : ℕ) : 0 ≤ q r ∧ q r ≤ 1 ∧ |c r-t| ≤ Real.sqrt (q r*(1-q r))/2+2*(1-q r) := by
    obtain ⟨l,u,h⟩ := unscaled a ha N (N+r) j hN off (psd _)
    exact normalize (by exact_mod_cast (by omega : 0<N+r)) l u h
  have lq : Tendsto q atTop (𝓝 (row a N/N)) := by
    apply (ratio_limit (square a N/N) (row a N/N) N Np).congr'
    filter_upwards with r
    dsimp [q]
    rw [affine a hN off,Nat.cast_add]
    ring
  have lc : Tendsto c atTop (𝓝 (a j)) := by
    apply (ratio_limit (((N-j:ℕ):ℝ)*a j) (a j) N Np).congr'
    filter_upwards with r
    dsimp [c]
    have eq : N+r-j=N-j+r := by omega
    rw [eq,Nat.cast_add,Nat.cast_add,add_mul]
  have l1 := le_of_tendsto_of_tendsto tendsto_const_nhds lq (Eventually.of_forall fun r => (b r).1)
  have l2 := le_of_tendsto_of_tendsto lq tendsto_const_nhds (Eventually.of_forall fun r => (b r).2.1)
  refine ⟨l1,l2,?_⟩
  have lm : Tendsto (fun r => 1-q r) atTop (𝓝 (1-row a N/N)) := tendsto_const_nhds.sub lq
  exact le_of_tendsto_of_tendsto ((lc.sub (tendsto_const_nhds (x:=t))).abs)
    (((lq.mul lm).sqrt.div_const 2).add (lm.const_mul 2)) (Eventually.of_forall fun r => (b r).2.2)

end Green42SampledKernelStability
