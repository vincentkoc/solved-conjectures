import Erdos722InvolutionMeanApproximation

/-! Propagate deficits in the two finite pair counts to a uniform error for their normalized mean. -/
namespace Erdos722.OddRegularPoisson
open HigherRegularPacking Filter Topology
noncomputable section

def oddCensusError (v r k : ℕ) : ℝ :=
  ((k:ℝ)+k^2)*(v:ℝ)^(2*r)/(v-k).choose k+
    (v:ℝ)^(2*r+2+k/3)/((v.choose k:ℝ)*(v-k).choose k)

theorem pair_product_loss {w p t A v S E H : ℕ} (src : 2*p≤w) (omitted : w≤2*p+S)
    (upper : t≤A*v) (miss : A*v≤t+E) (cap : w≤H) :
    2*p*t≤w*(A*v) ∧ w*(A*v)≤2*p*t+(S*(A*v)+H*E) := by
  constructor
  · exact Nat.mul_le_mul src upper
  · calc
      _≤(2*p+S)*(A*v) := Nat.mul_le_mul_right _ omitted
      _=2*p*(A*v)+S*(A*v) := Nat.add_mul ..
      _≤2*p*(t+E)+S*(A*v) := Nat.add_le_add_right (Nat.mul_le_mul_left _ miss) _
      _=2*p*t+(S*(A*v)+2*p*E) := by ring
      _≤_ := Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (src.trans cap)) _) _

theorem pair_mean_census_error {r k v d p t : ℕ} (rank : 0<r) (fits : 2*k≤v) (dmax : d≤v^r)
    (src : 2*p≤d^2) (omitted : d^2≤2*p+d*(k*v^(r-1)))
    (upper : t≤v.choose k*v) (miss : v.choose k*v≤t+(v.choose k*k^2+v^2*v^(k/3))) :
    |((d:ℝ)^2*v/(2*(v-k).choose k))-((p:ℝ)*t/((v.choose k:ℝ)*(v-k).choose k))|≤oddCensusError v r k := by
  let A := v.choose k
  let B := (v-k).choose k
  have ap : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have bp : 0<(B:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have dc : d^2≤v^(2*r) := (Nat.pow_le_pow_left dmax 2).trans_eq (by rw [←pow_mul];ring_nf)
  obtain ⟨lo,hi⟩ := pair_product_loss src omitted upper miss dc
  have cut : d*(k*v^(r-1))*(A*v)≤k*v^(2*r)*A := calc
    _≤v^r*(k*v^(r-1))*(A*v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ dmax)
    _=k*(v^r*(v^(r-1)*v))*A := by ring
    _=_ := by rw [←pow_succ,show r-1+1=r by omega,←pow_add,←two_mul]
  have up : d^2*(A*v)≤2*p*t+(k*v^(2*r)*A+v^(2*r)*(A*k^2+v^2*v^(k/3))) :=
    hi.trans (Nat.add_le_add_left (Nat.add_le_add_right cut _) _)
  have low : 2*(p:ℝ)*t≤(d:ℝ)^2*((A:ℝ)*v) := by exact_mod_cast lo
  have high : (d:ℝ)^2*((A:ℝ)*v)≤2*(p:ℝ)*t+
      ((k:ℝ)*(v:ℝ)^(2*r)*A+(v:ℝ)^(2*r)*((A:ℝ)*(k:ℝ)^2+(v:ℝ)^2*(v:ℝ)^(k/3))) := by exact_mod_cast up
  have sign : ((p:ℝ)*t/((A:ℝ)*B))≤(d:ℝ)^2*v/(2*(B:ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos ap bp) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right low bp.le]
  change |(d:ℝ)^2*v/(2*(B:ℝ))-(p:ℝ)*t/((A:ℝ)*B)|≤
    ((k:ℝ)+k^2)*(v:ℝ)^(2*r)/B+(v:ℝ)^(2*r+2+k/3)/((A:ℝ)*B)
  rw [abs_of_nonneg (sub_nonneg.mpr sign),pow_add,pow_add]
  have bound : (d:ℝ)^2*((A:ℝ)*v)-2*p*t≤
      2*((k:ℝ)*(v:ℝ)^(2*r)*A+(v:ℝ)^(2*r)*((A:ℝ)*(k:ℝ)^2+(v:ℝ)^2*(v:ℝ)^(k/3))) := by
    have nz : 0≤(k:ℝ)*(v:ℝ)^(2*r)*A+(v:ℝ)^(2*r)*((A:ℝ)*(k:ℝ)^2+(v:ℝ)^2*(v:ℝ)^(k/3)) := by positivity
    linarith
  field_simp
  nlinarith only [bound]

private theorem monomial_limit (a : ℕ) : HasPowerLimit (fun n : ℕ => (n:ℝ)^a) a 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [zpow_natCast,show (n:ℝ)≠0 by exact_mod_cast hn.ne']

theorem odd_census_error_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => oddCensusError v r (2*r+1)) atTop (𝓝 0) := by
  let k := 2*r+1
  have first := (monomial_limit (2*r)).div (HasPowerLimit.choose k k) (by positivity)
  have second := (monomial_limit (2*r+2+k/3)).div
    ((HasPowerLimit.choose 0 k).mul (HasPowerLimit.choose k k)) (by positivity)
  have a := first.vanish (by dsimp [k];omega)
  have b := second.vanish (by dsimp [k];omega)
  have h := (a.const_mul ((k:ℝ)+k^2)).add b
  simpa only [oddCensusError,k,Nat.sub_zero,mul_zero,add_zero,mul_div_assoc] using h

#print axioms oddCensusError
#print axioms pair_product_loss
#print axioms pair_mean_census_error
#print axioms odd_census_error_vanish
end
end Erdos722.OddRegularPoisson
