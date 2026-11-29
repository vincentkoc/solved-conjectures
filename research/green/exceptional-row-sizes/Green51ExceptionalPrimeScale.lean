import Green51ComparablePrimePairs

/-! # The prime-scale count of row sizes that exclude a second root orbit -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Filter Topology Real Finset

theorem exceptional_limit (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((exceptionSet X).card:ℝ)*log X/X) atTop (𝓝 (773/315:ℝ)) := by
  let main := fun X : ℕ => ((∑ s∈small,(X/s).primeCounting:ℕ):ℝ)*log X/X
  let scale := fun X : ℕ => log (X:ℝ)/X
  have tiny : Tendsto scale atTop (𝓝 0) := by
    simpa [scale,Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have m : Tendsto main atTop (𝓝 (773/315:ℝ)) := main_rate pnt
  have lower := m.sub (tiny.const_mul 63)
  have upper := (m.add (tiny.const_mul (cutoff:ℝ))).add ((sqrt_pair_rate pnt).const_mul 7)
  simp only [mul_zero,sub_zero,add_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have h := (finite_counts X).1
    have r : ((∑ s∈small,(X/s).primeCounting:ℕ):ℝ) ≤ (exceptionSet X).card+63 := by exact_mod_cast h
    have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)
    have pos : 0 ≤ scale X := div_nonneg lx (Nat.cast_nonneg _)
    have h' := mul_le_mul_of_nonneg_right r pos
    dsimp only [main,scale] at *
    ring_nf at h' ⊢
    linarith only [h']
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have h := (finite_counts X).2
    have r : ((exceptionSet X).card:ℝ) ≤ ((∑ s∈small,(X/s).primeCounting:ℕ):ℝ)+cutoff+7*((40*X).sqrt.primeCounting:ℝ)^2 := by exact_mod_cast h
    have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)
    have pos : 0 ≤ scale X := div_nonneg lx (Nat.cast_nonneg _)
    have h' := mul_le_mul_of_nonneg_right r pos
    dsimp only [main,scale] at *
    ring_nf at h' ⊢
    linarith only [h']

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.exceptional_limit
