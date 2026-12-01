import Green51TripleObservationDensity
import Green51OcticOmissionBudget

/-! # A positive uniform proportion of omissions in fixed octic graph families -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs
open scoped Topology Classical

namespace Green51TwistedGraphs

theorem octic_positive (k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (u a b d e z : ∀ n,Fin k → K n) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n in atTop,(1:ℝ)/4^k-ε <
      ((missed (family (u n) (a n) (b n) (d n) (e n) (z n))).card:ℝ)/(Fintype.card (K n):ℝ)^2 := by
  have loss := (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1)).comp grow
  have anchor := translated_fibres k 1 K grow (fun n => polynomialPart (u n) (d n) (e n))
    (fun n => leftMap (u n) (b n) (a n)) (fun n => rightMap (u n) (b n) (a n))
    (fun n => observation_at_zero (u n) (d n) (e n)) (fun n l => observation_degree (u n) (d n) (e n) l) (ε/2) (half_pos pos)
  filter_upwards [anchor,loss.eventually_lt_const (half_pos pos)] with n hn l
  change ((k:ℝ)+1)/(Fintype.card (K n):ℝ)<ε/2 at l
  change (1:ℝ)/2^((1+1)*k)-ε/2 < mass (observed (u n) (a n) (b n) (d n) (e n)) 0 at hn
  rw [show (2:ℝ)^((1+1)*k)=4^k by rw [pow_mul];norm_num] at hn
  have bound := scaled_omissions (u n) (a n) (b n) (d n) (e n) (z n) (odd n)
  rw [Fintype.card_fin] at bound
  linarith

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.octic_positive
