import CunninghamJonesTypicalDivisorCover
import CunninghamJonesLogarithmicBudget

/-! A sublinear loss in binary height still leaves a density-one set of degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Real Filter
open scoped Classical Topology
noncomputable section

theorem degree_failure_estimate (H : ℕ→ℕ) (mon : Monotone H) {X : ℕ}
    (xp : 0<X) (large : 2≤Nat.log 2 X) (hp : 0<H (Nat.log 2 X)) :
    let n := Nat.log 2 X
    ((lowOrderDegrees H X).card:ℝ)/X ≤
      1/(2:ℝ)^(n/2)+36*((H n:ℝ)/n)+1/(2:ℝ)^(H n) := by
  let n := Nat.log 2 X
  let b := n/2
  let h := H n
  obtain ⟨S,sc,cover⟩ := low_order_degree_cover (b:=b) (X:=X) hp H mon le_rfl
  have small := short_factor_multiples h X
  have bp : 0<b := by dsimp [b,n];omega
  have np : 0<n := by dsimp [n];omega
  have b3 : n≤3*b := by change n≤3*(n/2);omega
  have rb : 0<(b:ℝ) := by exact_mod_cast bp
  have rn : 0<(n:ℝ) := by exact_mod_cast np
  have rx : 0<(X:ℝ) := by exact_mod_cast xp
  have sub : 2^b*2^b≤X := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [b];omega : b+b≤n)).trans (Nat.pow_log_le_self 2 xp.ne')
  have front : ((2^b:ℕ):ℝ)/X≤1/(2:ℝ)^b := by
    rw [div_le_div_iff₀ rx (by positivity)]
    simpa using (by exact_mod_cast sub : (2:ℝ)^b*2^b≤X)
  have smooth : (S.card:ℝ)/X≤36*((h:ℝ)/n) := by
    rw [mul_div_assoc',div_le_div_iff₀ rx rn]
    have nr : (n:ℝ)*S.card≤(3*b)*S.card :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast b3) (Nat.cast_nonneg _)
    have rsc : (b:ℝ)*S.card≤4*X*(3*(h:ℝ)) := by exact_mod_cast sc
    nlinarith only [nr,rsc]
  have bad : ((exceptionalMultiples h X).card:ℝ)/X≤1/(2:ℝ)^h := by
    rw [div_le_div_iff₀ rx (by positivity)]
    simpa [mul_comm] using (by exact_mod_cast small :
      (2:ℝ)^h*((exceptionalMultiples h X).card:ℝ)≤X)
  have bound : ((lowOrderDegrees H X).card:ℝ) ≤ ((2^b:ℕ):ℝ)+S.card+(exceptionalMultiples h X).card := by
    exact_mod_cast cover
  exact (div_le_div_of_nonneg_right bound rx.le).trans (by simpa [add_div] using add_le_add (add_le_add front smooth) bad)

theorem degree_failure_density (H : ℕ→ℕ) (mon : Monotone H) (grow : Tendsto H atTop atTop)
    (slow : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((lowOrderDegrees H X).card:ℝ)/X) atTop (𝓝 0) := by
  have loglim := log_two_tendsto
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with z hz
    omega
  have powlim := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have a := (powlim.comp (half.comp loglim)).const_div_atTop (1:ℝ)
  have b := (slow.comp loglim).const_mul (36:ℝ)
  have c := (powlim.comp (grow.comp loglim)).const_div_atTop (1:ℝ)
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity) _ (by simpa using (a.add b).add c)
  filter_upwards [eventually_ge_atTop (1:ℕ),loglim.eventually_ge_atTop 2,
    (grow.comp loglim).eventually_ge_atTop 1] with X xp n h
  simpa only [one_div] using degree_failure_estimate H mon xp n h

#print axioms degree_failure_density
end
end CunninghamChain.JonesFactorCounting
