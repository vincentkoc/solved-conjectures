import Green51PerturbedGraphOmissionCounts
import Green51LowRankNeutralDensity

/-! # density bound for arbitrary additive perturbations of bounded joint rank -/

open scoped Pointwise

open Filter Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs Green51ReducedTrace
open scoped Classical Topology

namespace Green51CompressedCubicRows

theorem omission_lower (r k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (m : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n)=m n)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (u a b : ∀ n,Fin k → K n) (c : ∀ n,ℕ → Fin k → K n)
    (L : ∀ n,K n →ₗ[F] (Fin k → K n)) (z : ∀ n,Fin k → K n)
    (gap : Tendsto (fun n => m n-Module.finrank F (L n).range*2^(r+1+2)) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop,(1:ℝ)/2^k-ε <
      ((missed (family r (u n) (a n) (b n) (c n) (L n) (z n))).card:ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  let V := Fin k → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have dual : Fintype.card (Module.Dual F V)=2^k := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp [V]
  have half : 0 < ε/2 := by positivity
  have near := limit_lower (V := V) r K (fun n => Fin k → K n) m dim
    (fun n j => reciprocalMap (u n) (c n j)) L (fun n => forms (u n))
    (fun n => leftMap (u n) (b n) (a n)) (fun n => rightMap (u n) (b n) (a n)) gap half
  rw [dual,Nat.cast_pow,Nat.cast_ofNat] at near
  have grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop := by
    apply tendsto_atTop_mono _ gap
    intro n
    rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card]
    exact (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  have frac := (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1)).comp grow
  filter_upwards [near,frac.eventually_lt_const half] with n hn small
  change ((k:ℝ)+1)/(Fintype.card (K n):ℝ) < ε/2 at small
  change (1:ℝ)/2^k-ε/2 < Green51TwistedGraphs.mass (observed r (u n) (a n) (b n) (c n) (L n)) 0 at hn
  have lost := Green51CompressedCubicRows.scaled_omissions r (u n) (a n) (b n) (c n) (L n) (z n) (odd n)
  rw [Fintype.card_fin] at lost
  linarith

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.omission_lower
