import Green51OcticPositiveOmissions
import Green51OcticModelDensity

/-! # The reciprocal power-of-two lower bound for a fixed number of octic graphs -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs
open scoped Topology Classical

namespace Green51TwistedGraphs

theorem octic_lower (k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (u a b d e z : ∀ n,Fin k → K n) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n in atTop,(1:ℝ)/2^k-ε <
      ((missed (family (u n) (a n) (b n) (d n) (e n) (z n))).card:ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  let V := Fin k → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have dim : Fintype.card (Module.Dual F V)=2^k := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp [V]
  have near := with_translation 2 K grow (fun n => polynomialPart (u n) (d n) (e n))
    (fun n => rightMap (u n) (b n) (a n)) (fun n => leftMap (u n) (b n) (a n))
    (fun n l => observation_degree (u n) (d n) (e n) l) (0:V)
  rw [Metric.tendsto_nhds] at near
  have frac := (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1)).comp grow
  have root := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grow)
  have rooterr := (tendsto_const_nhds (x := (4:ℝ))).div_atTop root
  have third : 0<ε/3 := by positivity
  filter_upwards [near _ third,frac.eventually_lt_const third,rooterr.eventually_lt_const third] with n hn lin rt
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  change ((k:ℝ)+1)/(Fintype.card (K n):ℝ)<ε/3 at lin
  change 4/Real.sqrt (Fintype.card (K n):ℝ)<ε/3 at rt
  let model := fun p : (K n×K n)×K n =>
    polynomialPart (u n) (d n) (e n) p.1.1+leftMap (u n) (b n) (a n) p.1.2+rightMap (u n) (b n) (a n) p.2
  have normal := model_lower (reciprocalMap (u n) (e n)) (reciprocalMap (u n) (d n))
    (leftMap (u n) (b n) (a n)) (rightMap (u n) (b n) (a n))
  change 1/(Fintype.card (Module.Dual F V):ℝ)-4/Real.sqrt (Fintype.card (K n):ℝ) ≤ mass model 0 at normal
  rw [dim,Nat.cast_pow,Nat.cast_ofNat] at normal
  have sig := hn.1
  change -(ε/3) < mass (observed (u n) (a n) (b n) (d n) (e n)) 0 - mass model 0 at sig
  have budget := scaled_omissions (u n) (a n) (b n) (d n) (e n) (z n) (odd n)
  rw [Fintype.card_fin] at budget
  linarith

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.octic_lower
