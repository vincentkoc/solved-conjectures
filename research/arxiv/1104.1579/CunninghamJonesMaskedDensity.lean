import CunninghamJonesSampleTiles
import CunninghamJonesTotientProduct

/-! The exceptional prime proportion after one computable parameter omission,
uniformly for every sub-square-root parameter window. -/
namespace CunninghamChain.JonesParameterScales
open Finset Filter Real JonesOrderGrid
open scoped Topology Classical
noncomputable section

theorem large_fraction_bound (T : ℕ → ℕ) : ∀ᶠ X : ℕ in atTop,
    ((largeTotientPrimes (T X) X).card:ℝ)/X.primeCounting ≤
    4*((T X:ℝ)*(T X+1))/X := by
  filter_upwards [Erdos478.MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2] with X den two
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have xl : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have c : 0 < log 2/2 := by positivity
  have pp := pos_of_mul_pos_left ((mul_pos c xp).trans_le den) (log_pos xl).le
  have weight := large_prime_weight (T X) X (by omega)
  rw [div_le_div_iff₀ pp xp]
  apply (mul_le_mul_iff_right₀ c).mp
  nlinarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (largeTotientPrimes (T X) X).card),
    mul_le_mul_of_nonneg_right weight (Nat.cast_nonneg X.primeCounting)]

theorem large_fraction {T : ℕ → ℕ}
    (width : Tendsto (fun X : ℕ => (T X:ℝ)/sqrt X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((largeTotientPrimes (T X) X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have inv : Tendsto (fun X : ℕ => (sqrt (X:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have upper := (width.mul (width.add inv)).const_mul 4
  simp only [add_zero,mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [large_fraction_bound T,eventually_ge_atTop 1] with X est one
    have xp : (0:ℝ)<X := by exact_mod_cast one
    have sp := sqrt_pos.mpr xp
    change _ ≤ 4*((T X:ℝ)/sqrt X*((T X:ℝ)/sqrt X+(sqrt X)⁻¹))
    calc
      _ ≤ _ := est
      _ = _ := by field_simp [ne_of_gt xp,ne_of_gt sp]; nlinarith [sq_sqrt xp.le]

theorem small_fraction :
    Tendsto (fun X : ℕ => ((X.sqrt+1:ℕ):ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ Erdos478.MaximalWindows.small_prime_mass
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  apply add_le_add_left
  exact Real.nat_sqrt_le_real_sqrt

theorem masked_density {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/sqrt X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((badOutside (T X) X (candidates (cutoff X) (T X))).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  have early := vanishing_exceptions (α:=1/16) (by norm_num) (by norm_num)
  have upper := (early.add small_fraction).add (large_fraction width)
  simp only [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with X pos
    have sub : badBases (cutoff X) X ⊆ badBases ⌊(X:ℝ)^(1/16:ℝ)⌋₊ X := by
      intro q h
      obtain ⟨qx,t,pt,n,red⟩ := mem_filter.mp h
      obtain ⟨rt,lo,ot⟩ := mem_filter.mp pt
      have hi := (Nat.lt_succ_iff.mp (mem_range.mp rt)).trans (cutoff_small pos)
      exact mem_filter.mpr ⟨qx,t,mem_filter.mpr ⟨mem_range.mpr (by omega),lo,ot⟩,n,red⟩
    have bound := outside_weighted_count (cutoff X) (T X) X
    have cnt := card_le_card sub
    change _ ≤ _/_+_/_+_/_
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show _ ≤ (badBases ⌊(X:ℝ)^(1/16:ℝ)⌋₊ X).card+(X.sqrt+1)+(largeTotientPrimes (T X) X).card by omega)

#print axioms large_fraction_bound
#print axioms large_fraction
#print axioms small_fraction
#print axioms masked_density
end
end CunninghamChain.JonesParameterScales
