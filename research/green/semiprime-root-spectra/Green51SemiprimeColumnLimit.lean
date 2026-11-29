import Green51SemiprimeErrorScale

/-! # The exact leading constant for failed squarefree semiprime spectra -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Real Filter Topology Green51OrdinaryPrimeSpectra Green51RootSizeSieve

theorem column_prime_limit (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((∑ s∈forbiddenPrimes,(X/s).primeCounting:ℕ):ℝ)*log X/X)
      atTop (𝓝 (247/210:ℝ)) := by
  have h := tendsto_finsetSum forbiddenPrimes (fun s hs =>
    dilated_count pnt (small_range (forbidden_column hs).2.1).1)
  have val : (∑ s∈forbiddenPrimes, 1/(s:ℝ))=247/210 := by
    norm_num [forbiddenPrimes,sum_insert]
  rw [val] at h
  convert h using 1
  funext X
  simp only [Nat.cast_sum,sum_mul,sum_div]

theorem columns_limit (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((columns X).card:ℝ)*log X/X) atTop (𝓝 (247/210:ℝ)) := by
  have leading := column_prime_limit pnt
  have tiny : Tendsto (fun X : ℕ => log (X:ℝ)/X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lo := leading.sub (tiny.const_mul 36)
  simp only [mul_zero,sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo leading
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have pos : 0≤log (X:ℝ)/X := div_nonneg
      (log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)) (Nat.cast_nonneg _)
    have cast : ((∑ s∈forbiddenPrimes,(X/s).primeCounting:ℕ):ℝ) ≤ (columns X).card+36 := by
      exact_mod_cast (column_bounds X).2
    have b := mul_le_mul_of_nonneg_right cast pos
    ring_nf at b ⊢
    linarith only [b]
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)
    gcongr
    exact_mod_cast (column_bounds X).1

theorem semiprime_error_limit (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((failed 2 X).card:ℝ)*log X/X) atTop (𝓝 (247/210:ℝ)) := by
  have h := (columns_limit pnt).add (negligible pnt)
  rw [add_zero] at h
  apply h.congr
  intro X
  have eq : (remainder X).card+(columns X).card=(failed 2 X).card :=
    card_sdiff_add_card_eq_card (included X)
  have e : ((failed 2 X).card:ℝ)=(columns X).card+(remainder X).card := by
    rw [add_comm]; exact_mod_cast eq.symm
  rw [e]
  ring

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.column_prime_limit
#print axioms Green51SemiprimeReadouts.columns_limit
#print axioms Green51SemiprimeReadouts.semiprime_error_limit
