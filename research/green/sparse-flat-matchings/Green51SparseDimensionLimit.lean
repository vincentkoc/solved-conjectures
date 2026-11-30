import Green51SparseFlatAsymptotic

/-! # Sharp logarithmic dimension under a varying output-density constraint -/

open scoped Pointwise

open Filter Finset Green53BasisHoles
namespace Green51SparseFlatMatchings
open scoped Classical Topology Pointwise

theorem moving_rate (b : ℕ → ℕ) (enough : ∀ᶠ n in atTop, 9 ≤ b n)
    (sublog : Tendsto (fun n : ℕ => ((Nat.log 2 (b n+2)+1 : ℕ):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (least_dimension n (b n):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
  have low : Tendsto (fun n : ℕ => 1-((Nat.log 2 (b n+2)+1 : ℕ):ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub sublog
  have high : Tendsto (fun n : ℕ => 1+(4*(Nat.log 2 (Nat.log 2 n+1):ℝ)+36)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add Green51BirthdayFlatBound.secondary_ratio
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop (2^28+8),enough,Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n large hb pos
    have sand := (finite_sandwich large hb).1
    have amt : Nat.log 2 n ≤ least_dimension n (b n)+(Nat.log 2 (b n+2)+1) := by omega
    have real : (Nat.log 2 n:ℝ) ≤ (least_dimension n (b n):ℝ)+((Nat.log 2 (b n+2)+1:ℕ):ℝ) := by exact_mod_cast amt
    have hp : 0 < (Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    field_simp [hp.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (2^28+8),enough,Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n large hb pos
    have sand := (finite_sandwich large hb).2
    unfold cut_dim at sand
    have real : (least_dimension n (b n):ℝ) ≤ (Nat.log 2 n:ℝ)+(Nat.log 2 (Nat.log 2 n+1):ℝ)+7+7 := by exact_mod_cast sand
    have hp : 0 < (Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
    field_simp [hp.ne']
    linarith [show 0 ≤ (Nat.log 2 (Nat.log 2 n+1):ℝ) by positivity]

theorem fixed_rate {b : ℕ} (hb : 9 ≤ b) :
    Tendsto (fun n : ℕ => (least_dimension n b:ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 1) := by
  apply moving_rate (fun _ => b) (Eventually.of_forall fun _ => hb)
  have h := (tendsto_one_div_atTop_nhds_zero_nat.comp Green51BirthdayFlatBound.log_grows).const_mul
    ((Nat.log 2 (b+2)+1:ℕ):ℝ)
  simpa [Function.comp_def,div_eq_mul_inv] using h

theorem critical_dimension {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ) ≤ (1+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop (2^28+8),Green51BirthdayFlatBound.secondary_ratio.eventually_lt_const hε,
    Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n large rate pos
  have cap := canonical_upper large
  have real : (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ) ≤
      (Nat.log 2 n:ℝ)+(Nat.log 2 (Nat.log 2 n+1):ℝ)+7+7 := by unfold cut_dim at cap;exact_mod_cast cap
  have hp : 0 < (Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
  have small := (div_lt_iff₀ hp).mp rate
  nlinarith only [real,small,show 0 ≤ (Nat.log 2 (Nat.log 2 n+1):ℝ) by positivity]

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.moving_rate
#print axioms Green51SparseFlatMatchings.fixed_rate
#print axioms Green51SparseFlatMatchings.critical_dimension
