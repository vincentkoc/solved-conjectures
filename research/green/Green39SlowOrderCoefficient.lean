import Green39SimultaneousOrderProfile

/-! # Leading coefficient one on every critical abelian slice at slowly growing order -/

open Real Filter Topology Finset Green39ListExpansionMinimum Green39SimultaneousOrderProfile
open Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39SlowOrderCoefficient

theorem concentration (r : ℕ → ℕ) (increasing : Tendsto r atTop atTop)
    (slow : Tendsto (fun k : ℕ => (r k:ℝ)/log k) atTop (𝓝 0))
    {ε η : ℝ} (ep : 0<ε) (positive : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k → chance (fun A : Finset G =>
        ε ≤ |(minimum k (r k) A:ℝ)/(k*log k)-1|) k < η := by
  let e := min (ε/4) (1/4:ℝ)
  have epos : 0<e := lt_min (by positivity) (by norm_num)
  have esmall : e<1 := (min_le_right ..).trans_lt (by norm_num)
  have save := min_le_left (ε/4) (1/4:ℝ)
  change e ≤ ε/4 at save
  obtain ⟨h,_,law⟩ := uniform_profiles epos esmall positive
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [law,increasing.eventually_ge_atTop h,slow.eventually_lt_const epos,
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)] with k prob hr cost large kp
  intro G _ _ _ eq
  apply lt_of_le_of_lt (Green39TypicalDifferenceSet.chance_mono k ?_) (prob G eq)
  intro A bad good
  obtain ⟨low,hi⟩ := good (r k) hr
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have zz : 0<log (k:ℝ) := zero_lt_one.trans_le large
  have amp := (div_lt_iff₀ zz).mp cost
  have test : ((k-1:ℕ):ℝ)≤k := by exact_mod_cast Nat.sub_le k 1
  have extra : (r k:ℝ)*(k-1:ℕ) ≤ (r k:ℝ)*k := mul_le_mul_of_nonneg_left test (by positivity)
  have high := hi.trans (min_le_right ..)
  apply (not_lt_of_ge bad)
  apply abs_lt.mpr
  constructor
  · have base : (1-ε)*(k*log k) < minimum k (r k) A := by
        apply lt_of_le_of_lt _ low
        nlinarith only [mul_le_mul_of_nonneg_right (show e≤ε by linarith) (mul_pos kk zz).le]
    linarith only [(lt_div_iff₀ (mul_pos kk zz)).mpr base]
  · have cap' : (minimum k (r k) A:ℝ)<(1+ε)*(k*log k) := by
        nlinarith only [high,extra,mul_lt_mul_of_pos_right amp kk,
          mul_le_mul_of_nonneg_right (show 2*e≤ε by linarith) (mul_pos kk zz).le]
    linarith only [(div_lt_iff₀ (mul_pos kk zz)).mpr cap']

#print axioms concentration

end Green39SlowOrderCoefficient
