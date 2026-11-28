import CunninghamPopularPrimeDifferences

/-! Popular differences whose two seeds have clean orbits for both canonical recurrences. -/
namespace CunninghamChain.PopularGaps
open Finset Filter Real OrbitIsolation
open scoped Classical Topology

private lemma eventually_prime_count {b : ℝ} (lt : b<log 2) :
    ∀ᶠ n : ℕ in atTop, b*n ≤ (n.primeCounting:ℝ)*log n := by
  let e := (log 2-b)/2
  have ep : 0<e := by dsimp [e];linarith
  have inc : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ)≤(n:ℝ)+1) tendsto_natCast_atTop_atTop
  have little := inc.eventually (Real.isLittleO_log_id_atTop.bound ep)
  filter_upwards [little,eventually_gt_atTop 1] with n h large
  have nr : 1<(n:ℝ) := by exact_mod_cast large
  have sm : log ((n:ℝ)+1) ≤ e*((n:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1≤(n:ℝ)+1)),
      abs_of_nonneg (by linarith : 0≤(n:ℝ)+1)] using h
  have prime := (div_le_iff₀ (log_pos nr)).mp (Chebyshev.pi_ge n)
  have err := mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1≤2*n) ep.le
  dsimp only [e] at sm err
  linarith only [prime,sm,err]

/-- Every counted representation has the upstream exact singleton predicate at
both endpoints for both signs. The clean orbit also excludes every incoming prime. -/
theorem clean_representation {N g n : ℕ} {R : ℕ → ℕ}
    (h : n∈starts (cleanPrimes N (fun p => R p+1)) g) :
    ∀ p∈({n,n+g} : Finset ℕ), IsFirstKindChainOfLength p 1 ∧
      IsSecondKindChainOfLength p 1 ∧ CleanOrbit p (R p+1) := by
  obtain ⟨left,right⟩ := mem_filter.mp h
  intro p hp
  have mem : p∈cleanPrimes N (fun p => R p+1) := by
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  obtain ⟨prime,cl⟩ := mem_filter.mp mem
  have pp := Nat.prime_of_mem_primesLE prime
  refine ⟨⟨by decide,?_,cl.2 true 1 (by decide) (by change 1≤R p+1;omega)⟩,
    ⟨by decide,?_,cl.2 false 1 (by decide) (by change 1≤R p+1;omega)⟩,cl⟩ <;>
    intro i hi <;> have eq : i=0 := by omega
  · simpa [eq,firstKindTerm] using pp
  · simpa [eq,secondKindTerm] using pp

/-- Chebyshev's elementary lower bound supplies every fixed density parameter
below log 2, uniformly in the choice of the sublogarithmic orbit radius. -/
theorem clean_differences_at_density {η : ℝ} (ep : 0<η) (lt : η<log 2) :
    ∃ δ : ℝ, 0<δ ∧ ∀ R : ℕ → ℕ,
      Tendsto (fun n : ℕ => (R n:ℝ)/log n) atTop (𝓝 0) →
      ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 4*log N≤η*H → H≤N →
        δ*H ≤ ((popular (η^2/16) (cleanPrimes N (fun p => R p+1)) N H).card:ℝ) := by
  let b := (η+log 2)/2
  have eb : η<b := by dsimp [b];linarith
  have bl : b<log 2 := by dsimp [b];linarith
  have bp := ep.trans eb
  obtain ⟨δ,dp,main⟩ := popular_prime_differences ep
  refine ⟨δ,dp,?_⟩
  intro R small
  have ll := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have grow : Tendsto (fun n : ℕ => ((R n+1:ℕ):ℝ)/log n) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero,Function.comp_apply] using
      small.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ll)
  have dens := (density_one_clean_orbits grow).eventually_const_lt ((div_lt_one bp).mpr eb)
  filter_upwards [main,dens,eventually_prime_count bl,eventually_gt_atTop 1] with N applyMain half cheb nlarge
  intro H hl hs
  let A := cleanPrimes N (fun p => R p+1)
  have lg : 0<log (N:ℝ) := log_pos (by exact_mod_cast nlarge)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have pi : 0<(N.primeCounting:ℝ) := by
    by_contra! no
    have := mul_nonpos_of_nonpos_of_nonneg no lg.le
    linarith [mul_pos bp np]
  have density : (η/b)*N.primeCounting<A.card := (lt_div_iff₀ pi).mp half
  have sz : η*N≤(A.card:ℝ)*log N := by
    calc
      _ = (η/b)*(b*N) := by field_simp
      _ ≤ (η/b)*(N.primeCounting*log N) := mul_le_mul_of_nonneg_left cheb (div_nonneg ep.le bp.le)
      _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right density.le lg.le
  exact applyMain H A (filter_subset ..) sz hl hs

/-- In particular every cutoff from 6 log N through N yields a positive
proportion of gaps with at least N/(36 log² N) clean representations. -/
theorem popular_clean_differences : ∃ δ : ℝ, 0<δ ∧ ∀ R : ℕ → ℕ,
    Tendsto (fun n : ℕ => (R n:ℝ)/log n) atTop (𝓝 0) →
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 6*log N≤H → H≤N →
      δ*H ≤ ((popular (1/36) (cleanPrimes N (fun p => R p+1)) N H).card:ℝ) := by
  obtain ⟨δ,dp,main⟩ := clean_differences_at_density (by norm_num : (0:ℝ)<2/3)
    (by linarith [Real.log_two_gt_d9])
  refine ⟨δ,dp,fun R small => ?_⟩
  filter_upwards [main R small] with N atN
  intro H hl hs
  have bound := atN H (by linarith) hs
  norm_num at bound
  exact bound

#print axioms clean_representation
#print axioms clean_differences_at_density
#print axioms popular_clean_differences
end CunninghamChain.PopularGaps
