import Green53QuotientThresholdLaw

/-! # The second-moment limit above the quotient threshold -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2

theorem empty_limit {K d : ℕ} (dim : 2≤d) (phase : 1<loss_rate K d) (a : Cube d) :
    Tendsto (fun l => no_trial K (l+d) l a) atTop (𝓝 0) := by
  classical
  let M := Fintype.card (Cube d)
  have card : M=2^d := by simp [M,Fintype.card_pi,ZMod.card]
  have big : 3≤M := by
    rw [card]
    exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) dim)
  have Mr : (M:ℝ)=(2:ℝ)^d := by exact_mod_cast card
  have Mp : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have sub : (M:ℝ)-1≠0 := by
    have bound : (3:ℝ)≤M := by exact_mod_cast big
    linarith
  have one (H : Submodule F (Cube d)) : Tendsto (fun l => term K d l H) atTop (𝓝 0) := by
    by_cases top : H=⊤
    · simpa only [term,if_pos top] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    let h := Fintype.card H
    have hp : 1≤h := Fintype.card_pos
    have hr : (1:ℝ)≤h := by exact_mod_cast hp
    have proper : (h:ℝ)<2^d := by rw [←Mr]; exact_mod_cast proper_size H top
    have pos : 0≤pair_rate K M h :=
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg (overlap_bounds (by omega) hp).1 (sq_nonneg _)) _)
    have lt : pair_rate K M h<1 := by
      unfold pair_rate overlap_probability baseline
      rw [normalized_column _ _ Mp.ne' sub (by positivity),Mr]
      exact subspace_rate dim phase hr proper
    have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt).const_mul
      ((overlap_probability M h^d)^K/((prefactor M*baseline M^d)^K)^2)
    simpa only [term,if_neg top,mul_zero] using tend
  have limits := tendsto_finsetSum (univ : Finset (Submodule F (Cube d))) (fun H _ => one H)
  apply squeeze_zero' (Eventually.of_forall (fun l => by unfold no_trial; apply mass_nonneg))
    (Eventually.of_forall (fun l => no_trial_bound K d l a big (by omega)))
  simpa only [sum_const_zero] using limits

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.empty_limit
