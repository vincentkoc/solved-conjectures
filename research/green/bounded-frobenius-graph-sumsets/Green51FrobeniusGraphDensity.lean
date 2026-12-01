import Green51FrobeniusOmissionBudget
import Green51FrobeniusModelDensity

/-! # Asymptotic omission lower bound for cubic graphs with additive perturbations -/

open scoped Pointwise

open Filter Green51TwistedGraphs Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs
open scoped Classical Topology

namespace Green51ReducedTrace

theorem omission_lower (r k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (u a b : ∀ n,Fin k → K n) (c : ∀ n,ℕ → Fin k → K n)
    (z : ∀ n,Fin k → K n) {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ n in atTop,(1:ℝ)/2^k-ε < ((missed (graphs r (u n) (a n) (b n) (c n) (z n))).card:ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  let V := Fin k → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have dim : Fintype.card (Module.Dual F V)=2^k := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp [V]
  have half : 0 < ε/2 := by positivity
  have near := observed_neutral r K grow (fun n j => reciprocalMap (u n) (c n j))
    (fun n => leftMap (u n) (b n) (a n)) (fun n => rightMap (u n) (b n) (a n)) half
  rw [dim,Nat.cast_pow,Nat.cast_ofNat] at near
  have frac := (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1)).comp grow
  filter_upwards [near,frac.eventually_lt_const half] with n hn small
  change ((k:ℝ)+1)/(Fintype.card (K n):ℝ)<ε/2 at small
  change (1:ℝ)/2^k-ε/2 < mass (observation r (u n) (a n) (b n) (c n)) 0 at hn
  have lost := scaled_omissions r (u n) (a n) (b n) (c n) (z n) (odd n)
  rw [Fintype.card_fin] at lost
  linarith

end Green51ReducedTrace

#print axioms Green51ReducedTrace.omission_lower
