import MinModulusAllPrimeSizes
import MinModulusBinomialScale

/-! # The zero-one transition for uniformly sampled residue sets -/

open Finset Real Filter
open scoped Topology
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def primeFraction (n : ℕ) (p : Nat.Primes) :=
  @validFraction n p.val ⟨p.prop.ne_zero⟩

theorem fraction_range (n : ℕ) (p : Nat.Primes) :
    0 ≤ primeFraction n p ∧ primeFraction n p ≤ 1 := by
  let _ : NeZero p.val := ⟨p.prop.ne_zero⟩
  change 0 ≤ ((validSets n p.val).card:ℝ)/(p.val.choose n) ∧ _ ≤ 1
  constructor
  · positivity
  · by_cases hc : p.val.choose n=0
    · simp [primeFraction,validFraction,hc]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hc : 0 < (p.val.choose n:ℝ))).mpr
      have part := population_partition (n:=n) (p:=p.val)
      exact_mod_cast (show (validSets n p.val).card ≤ p.val.choose n by omega)

theorem below_binomial (p : ℕ → Nat.Primes)
    (h : Tendsto (fun n => ((p n).val:ℝ)/scale n) atTop (𝓝 0)) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 0) := by
  have upper := h.const_mul 6
  simp only [mul_zero] at upper
  refine squeeze_zero' (Eventually.of_forall fun n => (fraction_range n _).1) ?_ upper
  filter_upwards [eventually_ge_atTop 9] with n hn
  let _ : Fact (p n).val.Prime := ⟨(p n).prop⟩
  simpa only [primeFraction,mul_div_assoc] using (sampling_bounds_all (p:=(p n).val) hn).1

theorem above_binomial (p : ℕ → Nat.Primes)
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 0)) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 1) := by
  have upper := h.const_mul 2
  simp only [mul_zero] at upper
  have hzero : Tendsto (fun n => 1-primeFraction n (p n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (fraction_range n _).2) ?_ upper
    filter_upwards [eventually_ge_atTop 9] with n hn
    let _ : Fact (p n).val.Prime := ⟨(p n).prop⟩
    apply (sampling_bounds_all (p:=(p n).val) hn).2.trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub hzero

noncomputable def relativeSize (n : ℕ) (p : Nat.Primes) : ℝ :=
  (p.val:ℝ)*sqrt n/(4:ℝ)^n

theorem below_transition (p : ℕ → Nat.Primes)
    (h : Tendsto (fun n => relativeSize n (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 0) := by
  apply below_binomial
  have lim := h.div scale_asymptotic (by positivity)
  simp only [zero_div] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp [relativeSize]
  field_simp

theorem above_transition (p : ℕ → Nat.Primes)
    (h : Tendsto (fun n => relativeSize n (p n)) atTop atTop) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 1) := by
  apply above_binomial
  apply (scale_asymptotic.div_atTop h).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp [relativeSize]
  field_simp

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.fraction_range
#print axioms Arxiv.«2607.08366».RandomValidity.below_binomial
#print axioms Arxiv.«2607.08366».RandomValidity.above_binomial
#print axioms Arxiv.«2607.08366».RandomValidity.below_transition
#print axioms Arxiv.«2607.08366».RandomValidity.above_transition
