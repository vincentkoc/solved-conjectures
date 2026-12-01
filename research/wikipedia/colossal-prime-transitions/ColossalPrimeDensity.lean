import ColossalExceptionalBound

/-! Prime-normalized frequencies of realized consecutive ratios. -/

set_option pp.fullNames true

open Real Finset Filter
open scoped Topology

namespace ColossallyAbundantNumber.PrimeTransitions

noncomputable def realizedPrimes (X : ℕ) : Finset ℕ := by
  classical
  exact X.primesLE.filter Realized

private theorem prime_count_lower {X : ℕ} (hx : 100≤X) :
    (X:ℝ)/4 ≤ (X.primeCounting:ℝ)*log X := by
  have xr : (100:ℝ)≤X := by exact_mod_cast hx
  have xp : 0<(X:ℝ) := by linarith
  have lp := log_pos (by linarith : 1<(X:ℝ))
  have l := log_le_rpow_div (x:=(X:ℝ)+1) (by positivity) (by norm_num : 0<(1:ℝ)/2)
  rw [←sqrt_eq_rpow] at l
  have sq : √((X:ℝ)+1) ≤ (X:ℝ)/8 := by
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr xr) xp.le,xr]
  have two := one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
  norm_num at two
  have ge := (div_le_iff₀ lp).mp (Chebyshev.pi_ge X)
  linarith only [l,sq,ge,mul_le_mul_of_nonneg_left two xp.le]

theorem prime_normalized_bound {X : ℕ} (hX : 100≤X) :
    ((exceptions X).card:ℝ)/(X.primeCounting:ℝ) ≤ 32000/√(X:ℝ) := by
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have lp := log_pos (by exact_mod_cast (show 1<X by omega) : 1<(X:ℝ))
  have lower := prime_count_lower hX
  have pp : 0<(X.primeCounting:ℝ) := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h lp.le,lower,xp]
  apply (div_le_div_iff₀ pp (sqrt_pos_of_pos xp)).mpr
  apply le_of_mul_le_mul_right _ lp
  calc
    _ = (((exceptions X).card:ℝ)*log X)*√(X:ℝ) := by ring
    _ ≤ (8000*√(X:ℝ))*√(X:ℝ) := mul_le_mul_of_nonneg_right (quantitative_exceptions (by omega)) (sqrt_nonneg _)
    _ = 8000*(X:ℝ) := by rw [mul_assoc,mul_self_sqrt xp.le]
    _ ≤ _ := by linarith only [lower]

theorem exception_density :
    Tendsto (fun X : ℕ => ((exceptions X).card:ℝ)/(X.primeCounting:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    ((eventually_ge_atTop 100).mono fun _ hx => prime_normalized_bound hx)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Density one relative to all primes. Each numerator prime p admits a pair of
original consecutive weakly colossally abundant integers m,pm with p not dividing m. -/
theorem realization_density :
    Tendsto (fun X : ℕ => ((realizedPrimes X).card:ℝ)/(X.primeCounting:ℝ)) atTop (𝓝 1) := by
  have eqn : ∀ᶠ X : ℕ in atTop, 1-((exceptions X).card:ℝ)/(X.primeCounting:ℝ) =
      ((realizedPrimes X).card:ℝ)/(X.primeCounting:ℝ) := by
    classical
    filter_upwards [eventually_ge_atTop 2] with X hx
    have pos : 0<X.primeCounting := (show 0 < (2:ℕ).primeCounting by decide).trans_le (Nat.monotone_primeCounting hx)
    have pn : (X.primeCounting:ℝ)≠0 := by exact_mod_cast pos.ne'
    have sum : (realizedPrimes X).card+(exceptions X).card=X.primeCounting := by
      simpa only [realizedPrimes,exceptions,Nat.primesLE_card_eq_primeCounting] using
        card_filter_add_card_filter_not (s:=X.primesLE) (p:=Realized)
    have sum' : ((realizedPrimes X).card:ℝ)+((exceptions X).card:ℝ)=X.primeCounting := by exact_mod_cast sum
    field_simp
    linarith only [sum']
  apply Tendsto.congr' eqn
  simpa only [sub_zero] using exception_density.const_sub 1

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.prime_normalized_bound
#print axioms ColossallyAbundantNumber.PrimeTransitions.realization_density
