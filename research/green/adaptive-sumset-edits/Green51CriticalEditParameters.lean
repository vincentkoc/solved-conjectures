import Green51SlicePoissonHistogram
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Polynomial sampling and sparsity estimates throughout the critical range -/

open scoped Pointwise

open Filter Topology
namespace Green51RootedSumsetInfluence

theorem critical_room (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) {lam : ℝ} (pos : 0<lam)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam)) :
    ∃ K : ℕ, ∀ᶠ i in atTop, 0<d i ∧ 1296*(d i)^5≤ s i ∧ s i≤2^(d i) ∧
      (s i)^2≤2*K*2^(d i) ∧ d i*s i≤2^(d i) := by
  obtain ⟨K,kb⟩ := exists_nat_gt (lam+1)
  refine ⟨K,?_⟩
  have hi := mass.eventually_lt_const (by linarith : lam<(K:ℝ))
  have low := mass.eventually_const_lt (by linarith : lam/2<lam)
  have decay := (tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : 1<(2:ℝ))).comp gd
  have small := decay.eventually_lt_const (show 0<lam/1296^2 by positivity)
  filter_upwards [hi,low,small,(tendsto_atTop.mp gd) (2*K+1)] with i upper lower bound far
  let n := d i
  let a := s i
  let N : ℝ := 2^n
  have np : 0<N := by dsimp [N];positivity
  change (n:ℝ)^10/N<lam/1296^2 at bound
  change (a:ℝ)^2/(2*N)<K at upper
  change lam/2<(a:ℝ)^2/(2*N) at lower
  rw [div_lt_iff₀ (by positivity)] at upper
  rw [lt_div_iff₀ (by positivity)] at lower
  rw [div_lt_div_iff₀ np (by norm_num)] at bound
  have big : 1296*n^5≤a := by
    have b : (1296*(n:ℝ)^5)^2 ≤ (a:ℝ)^2 := by nlinarith only [lower,bound]
    exact_mod_cast (le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity : (0:ℝ)≤a) b)
  have budget : a^2≤2*K*2^n := by
    have h : (a:ℝ)^2≤2*K*N := by linarith only [upper]
    dsimp [N] at h
    exact_mod_cast h
  have ksmall : 2*K≤n := by dsimp [n];omega
  have dim : 0<n := by dsimp [n];omega
  have pow : n^2≤n^5 := Nat.pow_le_pow_right dim (by decide)
  have cmp : 2*K*n≤a := by nlinarith only [Nat.mul_le_mul_right n ksmall,pow,big]
  have sp : n*a≤2^n := by
    by_contra! fail
    have kp : 0<K := by exact_mod_cast (show (0:ℝ)<K by linarith)
    have strict := Nat.mul_lt_mul_of_pos_left fail (show 0<2*K by omega)
    nlinarith only [strict,budget,Nat.mul_le_mul_right a cmp]
  refine ⟨dim,big,?_,budget,sp⟩
  exact (Nat.le_mul_of_pos_left a dim).trans sp

theorem reciprocal_decay (d : ℕ→ℕ) (gd : Tendsto d atTop atTop) (C : ℝ) :
    Tendsto (fun i => C/((2:ℝ)^(d i))^2) atTop (𝓝 0) := by
  have growth := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp gd
  simpa only [sq,Function.comp_apply] using (tendsto_const_nhds (x:=C)).div_atTop (growth.atTop_mul_atTop₀ growth)

theorem dyadic_error (n H s : ℕ→ℕ) (gn : Tendsto n atTop atTop) (hs : ∀ᶠ i in atTop,0< s i)
    (range : Tendsto (fun i => (n i:ℝ)*H i/s i) atTop (𝓝 0)) :
    Tendsto (fun i => 3/(n i:ℝ)+2*(8*(n i:ℝ)+1)*H i/s i) atTop (𝓝 0) := by
  have ceiling := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp gn
  have a : Tendsto (fun i => 3/(n i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ceiling
  have b : Tendsto (fun i => 18*((n i:ℝ)*H i/s i)) atTop (𝓝 0) := by simpa using range.const_mul 18
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using a.add b)
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [(tendsto_atTop.mp gn) 1,hs] with i dim spos
    apply add_le_add (le_refl _)
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have x : (1:ℝ) ≤ n i := by exact_mod_cast dim
    nlinarith only [mul_le_mul_of_nonneg_right x (show (0:ℝ)≤H i by positivity)]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.critical_room
#print axioms Green51RootedSumsetInfluence.reciprocal_decay
#print axioms Green51RootedSumsetInfluence.dyadic_error
