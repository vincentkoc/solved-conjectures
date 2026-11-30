import Erdos722DenseCollisionVariance

/-! A common envelope for the variance after normalization. Its two terms
measure the loss from deleting the exposed points and the touching pairs. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv Filter Topology OddRegularPoisson RegularPoisson HigherRegularPacking RegularPacking
open scoped Classical
noncomputable section

def meanBound (v r k : ℕ) : ℝ := |fullRate r k| + |meanEnvelope v r k|

def varianceEnvelope (v r k : ℕ) : ℝ :=
  (meanBound v r k)^2*|(remainingOrbit v 0 k:ℝ)/remainingOrbit v (2*k) k-1| +
    (contactAllowance v (2*k) r k/(v:ℝ)^(denseDegree r k))*meanBound v r k

theorem contact_scale_zero {r k : ℕ} (dense : k≤2*r) :
    Tendsto (fun v : ℕ => (contactAllowance v (2*k) r k:ℝ)/(v:ℝ)^(denseDegree r k)) atTop (𝓝 0) := by
  have cut := ((power_monomial (2*r-k)).div (power_monomial (denseDegree r k)) (by norm_num)).vanish
    (by dsimp [denseDegree]; omega)
  let c : ℝ := (((k+1)^2*(2^(2*k))^2)*(k.factorial*2^(2*k)) : ℕ)
  have lim := cut.const_mul c
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards with v
  simp only [contactAllowance, c, Nat.cast_mul, Nat.cast_pow]
  ring

theorem variance_envelope_zero {r k : ℕ} (rk : r≤k) (size : 3≤k) (dense : k≤2*r) :
    Tendsto (fun v => varianceEnvelope v r k) atTop (𝓝 0) := by
  have mean := (tendsto_const_nhds (x:=|fullRate r k|)).add ((mean_envelope_zero rk size dense).abs)
  have loss := ((orbit_ratio_limit k).sub_const 1).abs
  have bound := ((mean.pow 2).mul loss).add ((contact_scale_zero dense).mul mean)
  simpa only [varianceEnvelope,meanBound,abs_zero,add_zero,sub_self,mul_zero,zero_mul] using bound

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem mean_proximity {r k : ℕ} (rank : 0<r) (rk : r≤k) (D : Finset (Finset G))
    (uniform : ∀ A∈D, A.card=k) (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (room : 2*k≤Fintype.card G) :
    |finiteMean (scaledCount D r k)-designRate D r k|≤meanEnvelope (Fintype.card G) r k := by
  rw [scaled_count_mean D uniform room]
  exact normalized_mean_bound rank rk D uniform thin room

theorem common_variance_bound {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k) (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r)
    (large : 8*k≤Fintype.card G) :
    let f := scaledCount D r k
    finiteMean (fun g => (f g-finiteMean f)^2) ≤ varianceEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  let μ := finiteMean (scaledCount D r k)
  let w := coverage D r k
  let B := meanBound v r k
  let rat := (remainingOrbit v 0 k:ℝ)/remainingOrbit v (2*k) k-1
  let e := (contactAllowance v (2*k) r k:ℝ)/(v:ℝ)^(denseDegree r k)
  have en : 0≤e := by dsimp [e]; positivity
  have wn : 0≤w := by dsimp [w,coverage]; positivity
  have wmax : w≤1 := by
    have vr : r≤Fintype.card G := by omega
    apply (div_le_one (by exact_mod_cast Nat.choose_pos vr : 0<((Fintype.card G).choose r:ℝ))).mpr
    exact_mod_cast partial_block_count D uniform thin
  have w2 : w^2≤1 := by nlinarith [mul_nonneg wn (sub_nonneg.mpr wmax)]
  have rate : |designRate D r k|≤|fullRate r k| := by
    rw [designRate,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) w2
  have gap := mean_proximity rank rk D uniform thin (by omega)
  have mb : |μ|≤B := by
    calc
      _ ≤ |μ-designRate D r k|+|designRate D r k| := by
        simpa only [sub_zero] using abs_sub_le μ (designRate D r k) 0
      _ ≤ |meanEnvelope v r k|+|fullRate r k| := add_le_add (gap.trans (le_abs_self _)) rate
      _ = _ := add_comm ..
  have ms : μ^2≤B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ) mb 2
  have lim := scaled_count_variance rank rk dense D uniform thin large
  exact lim.trans (add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self rat) (sq_nonneg μ)).trans
    (mul_le_mul_of_nonneg_right ms (abs_nonneg rat))) (mul_le_mul_of_nonneg_left ((le_abs_self μ).trans mb) en))

#print axioms meanBound
#print axioms varianceEnvelope
#print axioms contact_scale_zero
#print axioms variance_envelope_zero
#print axioms mean_proximity
#print axioms common_variance_bound
end
end Erdos722.DenseRegularCollisions
