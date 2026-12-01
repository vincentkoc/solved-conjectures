import MinModulusCriticalScale

/-! The aggregate probability contribution of each deficient rank vanishes at the critical scale. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Filter RandomValidity
open scoped Topology

theorem slice_estimate {k n p r : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp : 2*n+r+4 < p) (hr : r<k) :
    ((slice k n p r).card:ℝ)/(p:ℝ)^r ≤
      (((4:ℝ)^n)/p)^r * ((n:ℝ)+1)^(r*(k+1)) * (1-(1/2:ℝ)^(4*r))^n := by
  have inv : (1/2:ℝ)^(2*n*r) = 1/(((4:ℝ)^n)^r) := by
    rw [one_div_pow,pow_mul,pow_mul]
    norm_num
  have co := poor_bound r n
  rw [inv,←div_eq_mul_one_div] at co
  push_cast at co
  have pos : 0 < ((4:ℝ)^n)^r := by positivity
  have cap := (div_le_iff₀ pos).mp co
  have num : ((slice k n p r).card : ℝ) ≤ (poor r n).card*((n:ℝ)+1)^(r*k) := by
    exact_mod_cast slice_bound hn hp hr
  have ext := mul_le_mul_of_nonneg_right cap (pow_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (r*k))
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (num.trans ext) (pow_nonneg pp.le _)
    _ = _ := by
      rw [div_pow, Nat.mul_add, Nat.mul_one, pow_add]
      ring

theorem slice_decay (p : ℕ → Nat.Primes) {rate : ℝ}
    (critical : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate))
    {k r : ℕ} (hr : r<k) :
    Tendsto (fun n => (@slice k n (p n).val ⟨(p n).prop⟩ r).card / (((p n).val:ℝ)^r)) atTop (𝓝 0) := by
  let rho : ℝ := 1 - (1/2:ℝ)^(4*r)
  let C := |rate|+1
  have Cpos : 0<C := by dsimp [C]; positivity
  have bound := critical.eventually_lt_const (show rate<C by dsimp [C]; linarith [le_abs_self rate])
  have nonneg : 0 ≤ rho := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have lt : rho < 1 := by dsimp [rho]; have := pow_pos (by norm_num : (0:ℝ)<1/2) (4*r); linarith
  let h := r*(k+1)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one (r+h) nonneg lt).const_mul ((2*C)^r * (2:ℝ)^h)
  simp only [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop 4,eventually_modulus p critical r,bound] with n hn hp hC
  letI : Fact (p n).val.Prime := ⟨(p n).prop⟩
  have pp : 0 < ((p n).val:ℝ) := by exact_mod_cast (p n).prop.pos
  have four : (4:ℝ)^n/(p n).val ≤ 2*C*n := by
    have hscale := (div_lt_iff₀ pp).mp hC
    apply (div_le_iff₀ pp).mpr
    have mul := mul_le_mul_of_nonneg_left hscale.le (by positivity : 0 ≤ 2*(n:ℝ))
    nlinarith only [four_pow_bound hn,mul]
  have n2 : (n:ℝ)+1 ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  apply (slice_estimate (p:=(p n).val) (k:=k) (by omega) hp hr).trans
  change ((4:ℝ)^n/(p n).val)^r*((n:ℝ)+1)^h*rho^n ≤ _
  calc
    _ ≤ (2*C*n)^r*(2*(n:ℝ))^h*rho^n := by gcongr
    _ = _ := by simp only [mul_pow,pow_add]; ring

#print axioms Arxiv.«2607.08366».CriticalProfiles.slice_estimate
#print axioms Arxiv.«2607.08366».CriticalProfiles.slice_decay

end Arxiv.«2607.08366».CriticalProfiles
