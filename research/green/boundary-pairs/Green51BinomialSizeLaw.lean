import Green51BinomialError
import Mathlib.Probability.Distributions.Binomial

/-! # The binomial law for the size of the outer row -/

open scoped Pointwise

namespace Green51ProfileLaws
open Finset Filter MeasureTheory ProbabilityTheory Green51HyperplaneRoots Green51HyperplaneAsymptotic
open scoped Classical Pointwise Topology
noncomputable def rate : unitInterval := ⟨2/3,by constructor <;> norm_num⟩

theorem binomial_readout (m : ℕ) (K : Finset ℕ) :
    (binomial m rate).real (K : Set ℕ)=(weight m K : ℝ)/3^m := by
  rw [←sum_measureReal_singleton]
  unfold weight
  rw [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro k _
  rw [binomial_real_singleton,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  by_cases le : k≤m
  · have eq : (3:ℝ)^m=3^k*3^(m-k) := by rw [←pow_add,Nat.add_sub_of_le le]
    change (m.choose k : ℝ)*(2/3)^k*(1-2/3)^(m-k) = _
    rw [show (1-2/3:ℝ)=1/3 by norm_num,div_pow,div_pow,one_pow,eq]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : m<k)]

noncomputable def error (q : ℕ) : ℝ :=
  (1+((8*q-1).choose 2:ℝ)*7^(2*q))/((8*q-1:ℕ)*(3:ℝ)^(4*q))

theorem error_tends_to_zero : Tendsto error atTop (𝓝 0) := by
  let r : ℝ := 49/81
  have plain := tendsto_pow_const_mul_const_pow_of_lt_one 0 (show 0≤r by norm_num [r]) (show r<1 by norm_num [r])
  have quad := tendsto_pow_const_mul_const_pow_of_lt_one 2 (show 0≤r by norm_num [r]) (show r<1 by norm_num [r])
  have big : Tendsto (fun q:ℕ => (1+64*(q:ℝ)^2)*r^q) atTop (𝓝 0) := by
    simpa [add_mul,mul_assoc] using plain.add (quad.const_mul 64)
  apply squeeze_zero' (Eventually.of_forall (fun q => by unfold error; positivity)) _ big
  filter_upwards [eventually_ge_atTop 1] with q hq
  let d := 8*q-1
  have hD : 1≤d := by dsimp [d]; omega
  have choose : ((d.choose 2 : ℕ) : ℝ) ≤ (8*(q:ℝ))^2 := by
    exact_mod_cast (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left (Nat.sub_le (8*q) 1) 2)
  have one : (1:ℝ)≤49^q := one_le_pow₀ (by norm_num)
  have denom : (81:ℝ)^q ≤ (d:ℝ)*81^q := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD)
  change (1+(d.choose 2:ℝ)*7^(2*q))/((d:ℝ)*(3:ℝ)^(4*q)) ≤ _
  rw [pow_mul,pow_mul]
  norm_num1
  calc
    _ ≤ (1+(d.choose 2:ℝ)*49^q)/81^q := div_le_div_of_nonneg_left (by positivity) (by positivity) denom
    _ ≤ (49^q+(8*(q:ℝ))^2*49^q)/81^q := by gcongr
    _ = _ := by rw [div_pow]; ring

theorem uniform_events (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Finset ℕ,
      |((selected (Half n) K).card:ℝ)/(fixedFamily (Half n)).card -
        (binomial (4*scale n) rate).real (K:Set ℕ)| < ε := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  filter_upwards [(error_tends_to_zero.comp grow).eventually_lt_const pos] with n hn
  intro K
  rw [binomial_readout]
  exact lt_of_le_of_lt (distribution (scale n) (half_size n) K) hn

end Green51ProfileLaws

#print axioms Green51ProfileLaws.rate
#print axioms Green51ProfileLaws.binomial_readout
#print axioms Green51ProfileLaws.error
#print axioms Green51ProfileLaws.error_tends_to_zero
#print axioms Green51ProfileLaws.uniform_events
