import Erdos722InvolutionTargetRates
import Erdos722FixedMatchingPairTargets
import Erdos722OddMeanErrorAlgebra

/-! A uniform error bound for the mean number of exchanged disjoint pairs
under a single prescribed shift. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology HigherRegularPacking DenseRegularCollisions OddRegularPoisson
open scoped Classical
noncomputable section

def pairRemainder (v r k : ℕ) : ℝ :=
  ((k:ℝ)*(v:ℝ)^(2*r-1))/(2*((v-k).choose k:ℝ))+
  (v:ℝ)^(2*r+1)*((v-2).choose (k-2):ℝ)/(2*((v.choose k:ℝ)*(v-k).choose k))

theorem prescribed_pair_deficit {r k v d p t : ℕ} (rank : 0<r) (room : 2*k≤v) (cap : d≤v^r)
    (src : 2*p≤d^2) (omitted : d^2≤2*p+d*(k*v^(r-1))) (dst : t≤v.choose k)
    (miss : v.choose k≤t+v*((v-2).choose (k-2))) :
    |(d:ℝ)^2/(2*((v-k).choose k:ℝ))-(p:ℝ)*t/((v.choose k:ℝ)*(v-k).choose k)|≤pairRemainder v r k := by
  let A := v.choose k
  let B := (v-k).choose k
  let E := (v-2).choose (k-2)
  have ap : 0<(A:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤v)
  have bp : 0<(B:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤v-k)
  have sq : d^2≤v^(2*r) := (Nat.pow_le_pow_left cap 2).trans_eq (by rw [←pow_mul];ring_nf)
  obtain ⟨lo,hi⟩ := pair_product_loss (v:=1) src omitted (by simpa using dst) (by simpa using miss) sq
  simp only [mul_one] at lo hi
  have loss : d*(k*v^(r-1))*A≤k*v^(2*r-1)*A := by
    have eq : 2*r-1=r+(r-1) := by omega
    rw [eq,pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_right A (Nat.mul_le_mul_right (k*v^(r-1)) cap)
  have low : 2*(p:ℝ)*t≤(d:ℝ)^2*A := by exact_mod_cast lo
  have up : d^2*A≤2*p*t+(k*v^(2*r-1)*A+v^(2*r+1)*E) := by
    apply hi.trans
    rw [pow_succ v (2*r)]
    change 2*p*t+(d*(k*v^(r-1))*A+v^(2*r)*(v*E))≤_
    rw [←Nat.mul_assoc (v^(2*r)) v E]
    exact Nat.add_le_add_left (Nat.add_le_add_right loss _) _
  have high : (d:ℝ)^2*A≤2*(p:ℝ)*t+((k:ℝ)*(v:ℝ)^(2*r-1)*A+(v:ℝ)^(2*r+1)*E) := by exact_mod_cast up
  have sign : (p:ℝ)*t/((A:ℝ)*B)≤(d:ℝ)^2/(2*(B:ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos ap bp) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right low bp.le]
  change |(d:ℝ)^2/(2*(B:ℝ))-(p:ℝ)*t/((A:ℝ)*B)|≤
    ((k:ℝ)*(v:ℝ)^(2*r-1))/(2*(B:ℝ))+(v:ℝ)^(2*r+1)*E/(2*((A:ℝ)*B))
  rw [abs_of_nonneg (sub_nonneg.mpr sign)]
  field_simp
  linarith only [high]

theorem pair_remainder_vanish {r : ℕ} (rank : 0<r) :
    Tendsto (fun v => pairRemainder v r (2*r)) atTop (𝓝 0) := by
  let k := 2*r
  have pos : (1/(k.factorial:ℝ))≠0 := by positivity
  have a := ((power_monomial (2*r-1)).div (HasPowerLimit.choose k k) pos).vanish (by dsimp [k];omega)
  have b := (((power_monomial (2*r+1)).mul (HasPowerLimit.choose 2 (k-2))).div
    ((HasPowerLimit.choose 0 k).mul (HasPowerLimit.choose k k)) (mul_ne_zero pos pos)).vanish (by dsimp [k];omega)
  have lim := (a.const_mul ((k:ℝ)/2)).add (b.div_const 2)
  simp only [mul_zero,zero_div,add_zero] at lim
  apply lim.congr'
  filter_upwards [] with v
  simp only [pairRemainder,Nat.sub_zero,k]
  ring

#print axioms pairRemainder
#print axioms prescribed_pair_deficit
#print axioms pair_remainder_vanish
end
end Erdos722.PrescribedInvolution
