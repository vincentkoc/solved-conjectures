import Erdos722ArbitraryTraceAvoidance

/-! An explicit threshold for simultaneously avoiding all admissible powers of
a cycle when the free order is at least a fixed fraction of the design order. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped BigOperators
noncomputable section

def orbitConstant (a t k : ℕ) := t*(k.factorial*2^(2*k))*a^k

private theorem trace_power {v u t k a r : ℕ} (uv : u≤v) (fraction : v≤a*(v-u))
    (ap : 0<a) (gap : 2*t≤k) (rt : r<t) :
    v^(k-2*t)*(u.choose r*incidenceNumber v t k r^2)≤a^k*(v-u)^(k-r) := by
  have incidence : incidenceNumber v t k r≤v^(t-r) :=
    (Nat.div_le_self ..).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  have choices := (Nat.choose_le_pow u r).trans (Nat.pow_le_pow_left uv r)
  have counts := Nat.mul_le_mul_left (v^(k-2*t)) (Nat.mul_le_mul choices (Nat.pow_le_pow_left incidence 2))
  rw [←pow_mul,←pow_add,←pow_add,show k-2*t+(r+(t-r)*2)=k-r by omega] at counts
  refine counts.trans ((Nat.pow_le_pow_left fraction _).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ap (Nat.sub_le ..))

theorem scaled_trace_cost {v u t k a : ℕ} (uv : u≤v) (free : 0<v-u)
    (fraction : v≤a*(v-u)) (ap : 0<a) (gap : 2*t≤k) :
    (v:ℝ)^(k-2*t)*traceCost v u t k≤orbitConstant a t k := by
  let C := k.factorial*2^(2*k)
  have term (r : Fin t) :
      (v:ℝ)^(k-2*t)*((u.choose r.val:ℝ)*(incidenceNumber v t k r.val:ℝ)^2*
        matchCost (v-u) k (k-r.val))≤(C:ℝ)*a^k := by
    have h := trace_power uv fraction ap gap r.isLt
    have n : v^(k-2*t)*(u.choose r.val*incidenceNumber v t k r.val^2)*C ≤
        C*a^k*(v-u)^(k-r.val) := by
      calc
        _ ≤ (a^k*(v-u)^(k-r.val))*C := Nat.mul_le_mul_right _ h
        _ = _ := by ac_rfl
    have den := pow_pos (Nat.cast_pos.mpr free : (0:ℝ)<(v-u:ℕ)) (k-r.val)
    unfold matchCost
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ den]
    rw [←mul_assoc]
    exact_mod_cast n
  rw [traceCost,mul_sum]
  have bound := sum_le_sum (s:=univ) (fun r _ => term r)
  refine bound.trans_eq ?_
  simp [C,orbitConstant,Nat.cast_mul,mul_assoc]

theorem cost_below_one {v u t k a m : ℕ} (uv : u≤v) (free : 0<v-u)
    (fraction : v≤a*(v-u)) (ap : 0<a) (gap : 2*t≤k) (budget : m*orbitConstant a t k<v^(k-2*t)) :
    (m:ℝ)*traceCost v u t k<1 := by
  have vp : 0<(v:ℝ) := by exact_mod_cast (by omega : 0<v)
  apply (mul_lt_mul_iff_right₀ (pow_pos vp (k-2*t))).mp
  rw [mul_one]
  calc
    _=(m:ℝ)*((v:ℝ)^(k-2*t)*traceCost v u t k) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (scaled_trace_cost uv free fraction ap gap) (Nat.cast_nonneg _)
    _<_ := by exact_mod_cast budget

#print axioms scaled_trace_cost
#print axioms cost_below_one
end
end Erdos722.CyclicPacking
