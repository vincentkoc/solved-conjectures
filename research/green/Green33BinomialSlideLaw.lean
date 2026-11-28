import Green33KernelRepresentations
import Green33FixedKernelMean
open Finset Filter Green33SlideFloor Green33LayerSlides
open scoped Pointwise BigOperators Topology
namespace Green33KernelLaw
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

/-- One uniform error estimate on the entire unit interval for the
generating function of the actual unordered representation count. -/
theorem binomial_pgf_error (π : H →+ ZMod m) (onto : Function.Surjective π)
    (T B : Finset H) (sub : B ⊆ T) (one : Set.InjOn π B) (z : ℝ) (zp : 0 ≤ z) (zc : z ≤ 1) :
    let K := Fintype.card π.ker
    |repPGF π T z - (1+(z-1)/(K : ℝ))^K| ≤
      (((T.card+1).choose 2 : ℕ) : ℝ)/Fintype.card H - 1 +
      2*(1-((T+T).card : ℝ)/Fintype.card H) + 2*(omittedPairs T B/Fintype.card H) := by
  let K := Fintype.card π.ker
  let N : ℝ := Fintype.card H
  let x : ℝ := 1+(z-1)/(K : ℝ)
  let q (c : ZMod m) := (singlesRow π B c).card
  have np : 0 < N := by dsimp [N]; positivity
  have kp : (0 : ℝ) < K := by dsimp [K]; positivity
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty π.ker)
  have xp : 0 ≤ x := by dsimp [x]; rw [← neg_le_iff_add_nonneg']; apply (le_div_iff₀ kp).mpr; linarith
  have xc : x ≤ 1 := by dsimp [x]; linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr zc) kp.le]
  have step : 1-x ≤ 1/(K : ℝ) := by dsimp [x]; apply (le_div_iff₀ kp).mpr; field_simp; linarith
  have pred : cellPGF π B z = 𝔼 c : ZMod m, x^(q c) := by
    unfold cellPGF
    simp_rw [singles_pgf π B one]
    exact expect_projection π onto (fun c => x^(q c))
  have bound : |cellPGF π B z-x^K| ≤ (∑ c : ZMod m, |(q c : ℝ)-K|)/N := by
    rw [pred,← Fintype.expect_const (ι := ZMod m) (x^K),← expect_sub_distrib]
    apply (abs_expect_le _ _).trans
    calc
      _ ≤ 𝔼 c : ZMod m, |(q c : ℝ)-K|/K := by
        apply expect_le_expect
        intro c _
        exact (trial_error x xp xc (q c) K).trans (by rw [←mul_one_div]; exact mul_le_mul_of_nonneg_left step (abs_nonneg _))
      _ = _ := by
        rw [expect_eq_sum_div_card,←sum_div,card_univ,ZMod.card,div_div,mul_comm (K : ℝ)]
        congr 1
        dsimp only [K,N]
        exact_mod_cast (order_product π onto).symm
  let L := omittedPairs T B
  have top := abs_sub_le (repPGF π T z) (cellPGF π B z) (x^K)
  have add := add_le_add (generating_difference π onto T B sub one z zp zc) bound
  have row := row_slot_error π onto B one
  have hc : ((T+T).card : ℝ) + (B.card.choose 2 : ℝ) ≤ (crossSet π B).card + ((T.card+1).choose 2 : ℝ) := by exact_mod_cast missing_pair_budget π T B sub one
  change |repPGF π T z-x^K| ≤ _/N-1+2*(1-_/N)+2*(L/N)
  apply (top.trans add).trans
  change L/N+_/N ≤ _
  field_simp [np.ne']
  dsimp only [L,omittedPairs,N,q] at *
  linarith
#print axioms binomial_pgf_error

/-- Along a near-full critical sequence of fixed kernel order K, the PGF
of the actual ordinary unordered count converges uniformly on [0,1] to
that of Binomial(K,1/K). The randomness is over a target and layer shifts. -/
theorem fixed_binomial_pgf {ι : Type*} {l : Filter ι} (n m : ι → ℕ+) (T : ∀ i, Finset (ZMod (n i)))
    (π : ∀ i, ZMod (n i) →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i)) (K : ℕ)
    (degree : ∀ i, Fintype.card (π i).ker = K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |repPGF (π i) (T i) z - (1+(z-1)/(K : ℝ))^K| < ε := by
  intro ε ep
  have h := fixed_error_tendsto n m T π K degree grow crit dense
  filter_upwards [h.eventually_lt_const ep] with i hi
  intro z zp zc
  have inc : singleCore (π i) (T i) ⊆ T i := filter_subset _ _
  exact (by simpa only [degree,ZMod.card] using
    binomial_pgf_error (π i) (onto i) (T i) _ inc (core_inj _ _) z zp zc : _ ≤ _).trans_lt hi
#print axioms fixed_binomial_pgf

end Green33KernelLaw
