import CunninghamJonesLocalFactorCollisions
import CunninghamJonesLogarithmicBudget

/-! The number of distinct dyadic factors is of order at most degree divided by logarithm of degree. -/
namespace CunninghamChain.JonesFactorCounting
open Filter

theorem precision_linear_log (j : ℕ) : precision j≤16*(j+2)*(Nat.log 2 (j+2)+1) := by
  have h : 3*(j+1)≤((j+2)*2)*2 := by omega
  have bound := Nat.log_mono_right (b:=2) h
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at bound
  have l : 1≤Nat.log 2 (j+2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp)
  unfold precision
  nlinarith only [Nat.mul_le_mul_left (2*j+1) (show 2*(Nat.log 2 (3*(j+1))+1)≤2*(Nat.log 2 (j+2)+3) by omega),
    Nat.mul_le_mul_left j l,l]

private theorem fourth_payment {v m k e : ℕ} (ep : 0<e) (km : k ≤ m)
    (cost : e≤16*v*m) (dyadic : 2^(4*k)≤v) (fee : 4096*m^6≤v) :
    k*2^k*(e.sqrt+1)≤v := by
  have s : (e.sqrt+1)^2≤4*e := by
    have h := Nat.sqrt_le e
    have b : e.sqrt≤e := Nat.sqrt_le_self e
    nlinarith only [h,b,ep]
  have s4 : (e.sqrt+1)^4≤(64*v*m)^2 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (s.trans (by nlinarith only [cost])) _
  have lim : (k*2^k*(e.sqrt+1))^4 ≤ m^4*v*(64*v*m)^2 := by
    rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm k 4]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left km _) dyadic) s4
  have rhs : m^4*v*(64*v*m)^2≤v^4 := by
    calc _ = (4096*m^6)*v^3 := by ring
         _ ≤ v*v^3 := Nat.mul_le_mul_right _ fee
         _ = v^4 := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp (lim.trans rhs)

theorem eventual_local_factors : ∀ᶠ j : ℕ in atTop,
    (Nat.log 2 (j+2)+1)*(localFactors j).card≤32*(j+2) := by
  have grow : Tendsto (fun j : ℕ => j+2) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j 2) tendsto_id
  filter_upwards [grow.eventually (log_payment 4096 6),grow.eventually (log_two_tendsto.eventually_ge_atTop 16),
    eventually_ge_atTop (1:ℕ)] with j fee big hj
  let v := j+2
  let m := Nat.log 2 v+1
  let k := m/8
  have kl : 4*k≤Nat.log 2 v := by change 4*((Nat.log 2 v+1)/8)≤Nat.log 2 v;omega
  have dyadic := (Nat.pow_le_pow_right (by decide : 1≤2) kl).trans (Nat.pow_log_le_self 2 (by dsimp [v];omega))
  have ep : 0<precision j := Nat.zero_lt_succ _
  have pay := fourth_payment (v:=v) (m:=m) ep (Nat.div_le_self m 8)
    (precision_linear_log j) dyadic fee
  have c := local_factor_count (K:=k) hj (sufficient_precision hj)
  have km : m≤16*k := by change 16≤Nat.log 2 v at big;dsimp [k,m];omega
  apply (Nat.mul_le_mul_right _ km).trans
  change 16*k*(localFactors j).card≤32*v
  change k*(localFactors j).card≤j+1+k*2^k*((precision j).sqrt+1) at c
  change k*2^k*((precision j).sqrt+1)≤j+2 at pay
  change 16*k*(localFactors j).card≤32*(j+2)
  nlinarith only [c,pay]

#print axioms precision_linear_log
#print axioms eventual_local_factors
end CunninghamChain.JonesFactorCounting
