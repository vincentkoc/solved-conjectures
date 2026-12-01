import Erdos478DeficitEntropyEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform over all lists and feasible sample sizes, with an explicit
finite prefactor. The exponent is expressed on the actual pair scale. -/
open Finset Filter
open scoped Topology
namespace Erdos478.SampledRepeats
open FiberLogSurvival
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem intrinsic_repeat_tail (V : Finset α) (f : α → β) (r h : ℕ) (ph : 0<h) (fits : h≤V.card)
    (mass : 0<pairMass (V.image f) (excess V f)) {c : ℝ} (pc : 0<c) (lc : c<1)
    (limit : (r:ℝ)≤c*timeScale V f h) :
    fractionIn V (fun J ↦ repeats J f≤r) h≤Real.exp 1*(1+timeScale V f h)^2*Real.exp (-(rate c*timeScale V f h)) := by
  let t := timeScale V f h
  have hn : (0:ℝ)<V.card := by exact_mod_cast ph.trans_le fits
  have ht : 0<t := by
    dsimp [t,timeScale]
    exact mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast mass)) (div_pos (by exact_mod_cast ph) hn)
  let e := 1/(1+t)
  have pe : 0<e := by dsimp [e];positivity
  have se : e<1 := by dsimp [e];apply (div_lt_one (by positivity)).mpr;linarith
  have b := fixed_deficit_bound V f r h ph fits mass pe se (sub_nonneg.mpr lc.le) (by linarith : 1-c<1)
  change e*_* (1-(1-c))^r≤(1+(1-e)*(1-c)*t)*Real.exp (-((1-e)*(1-c)*t)) at b
  rw [sub_sub_cancel] at b
  exact entropy_algebra (by dsimp [fractionIn];positivity) pc lc ht rfl limit b

theorem absorb_prefactor {ρ A : ℝ} (lt : A<ρ) :
    ∀ᶠ t : ℝ in atTop,Real.exp 1*(1+t)^2*Real.exp (-(ρ*t))≤Real.exp (-(A*t)) := by
  let d := ρ-A
  have pd : 0<d := sub_pos.mpr lt
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (24*Real.exp 1/d^3)] with t big scale
  have pt : 0≤t := by linarith
  have powbound := Real.pow_div_factorial_le_exp (d*t) (mul_nonneg pd.le pt) 3
  norm_num at powbound
  have cubic : 24*Real.exp 1≤t*d^3 := (div_le_iff₀ (pow_pos pd _)).mp scale
  have line : 1+t≤2*t := by linarith
  have sq : (1+t)^2≤(2*t)^2 := by gcongr
  have cost : Real.exp 1*(1+t)^2≤Real.exp (d*t) := by
    apply le_trans (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le)
    apply le_trans _ powbound
    nlinarith [mul_le_mul_of_nonneg_right cubic (sq_nonneg t)]
  calc
    _ ≤ Real.exp (d*t)*Real.exp (-(ρ*t)) := mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add];congr 1;dsimp [d];ring

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.intrinsic_repeat_tail
#print axioms Erdos478.SampledRepeats.absorb_prefactor
