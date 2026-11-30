import Erdos722DensePairMeanLimits
import Erdos722OddPairMeanApproximation

/-! The expected normalized count differs uniformly from the covered fraction
squared times the full-design coefficient by an error depending only on the order. -/

namespace Erdos722.DenseRegularCollisions
open Finset RegularPoisson OddRegularPoisson HigherRegularPacking RegularPacking PoissonOverlap Filter Topology
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def meanEnvelope (v r k : ℕ) : ℝ :=
  meanRemainder v r k/(v:ℝ)^(denseDegree r k) + |principalScale v r k-fullRate r k|

def designRate (D : Finset (Finset G)) (r k : ℕ) : ℝ := (coverage D r k)^2 * fullRate r k

omit [Group G] [Fintype G] [DecidableEq G] in
theorem mean_envelope_zero {r k : ℕ} (rk : r≤k) (size : 3≤k) (dense : k≤2*r) :
    Tendsto (fun v => meanEnvelope v r k) atTop (𝓝 0) := by
  have a := normalized_mean_remainder_zero size dense
  have b := ((principal_scale_limit rk dense).sub_const (fullRate r k)).abs
  simpa only [meanEnvelope,sub_self,abs_zero,add_zero] using a.add b

theorem normalized_mean_bound {r k : ℕ} (rank : 0<r) (rk : r≤k)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (room : 2*k≤Fintype.card G) :
    let v := Fintype.card G
    let μ := markedMean (orientedSources D) (regularPairTargets G k) k k 0 / (v:ℝ)^(denseDegree r k)
    |μ-designRate D r k|≤meanEnvelope v r k := by
  let v := Fintype.card G
  let P := orientedSources D
  let T := regularPairTargets G k
  let y := (v:ℝ)^(denseDegree r k)
  let f := (D.card:ℝ)^2*v/(2*((v-k).choose k:ℝ))
  let w := coverage D r k
  have dc : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have s := oriented_source_census rank rk D uniform thin
  have t := target_census (G:=G) (k:=k) room
  have err := raw_mean_remainder rank room dc s.1 s.2 t.1 t.2
  have yp : 0<y := pow_pos (by exact_mod_cast Fintype.card_pos : (0:ℝ)<v) _
  have gap : |markedMean P T k k 0/y-f/y|≤meanRemainder v r k/y := by
    rw [←sub_div, abs_div, abs_of_pos yp, abs_sub_comm]
    apply div_le_div_of_nonneg_right _ yp.le
    simpa only [markedMean, pairOrbitCount, Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_mul]
      using err
  have wc : w≤1 := by
    have vr : r≤Fintype.card G := by omega
    apply (div_le_one (by exact_mod_cast Nat.choose_pos vr : 0<((Fintype.card G).choose r:ℝ))).mpr
    exact_mod_cast partial_block_count D uniform thin
  have wn : 0≤w := by dsimp [w,coverage]; positivity
  have w2 : w^2≤1 := by nlinarith [mul_nonneg wn (sub_nonneg.mpr wc)]
  have fac : f/y=w^2*principalScale v r k := by
    have orig := raw_mean_factor D rk room
    change f=w^2*((v:ℝ)*pairEnvelope v r k 0/2) at orig
    rw [orig]
    unfold principalScale
    dsimp only [y]
    ring
  change |markedMean P T k k 0/y - w^2*fullRate r k| ≤ meanRemainder v r k/y+_
  refine (abs_sub_le _ (f/y) _).trans (add_le_add gap ?_)
  rw [fac,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg w)]
  exact mul_le_of_le_one_left (abs_nonneg _) w2

#print axioms meanEnvelope
#print axioms designRate
#print axioms mean_envelope_zero
#print axioms normalized_mean_bound
end
end Erdos722.DenseRegularCollisions
