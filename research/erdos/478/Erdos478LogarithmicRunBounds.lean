import Erdos478CollisionRunTails
import Mathlib.Data.Nat.Log

/-! Explicit logarithmic window lengths and a vanishing simultaneous
exception bound. The inner logarithm controls the two rounding losses. -/
namespace Erdos478.CollisionRuns
open Filter Topology
noncomputable section

def logLength (T : ℕ) := Nat.log 2 T
def logAllowance (T : ℕ) := Nat.clog 2 (logLength T+1)
def hitLength (T : ℕ) := logLength T-2*logAllowance T
def missLength (T : ℕ) := logLength T+logAllowance T+1

theorem no_hit_exp {r T c : ℕ} (blocks : 2^r*c≤T/r) :
    (1-(1/2 : ℝ)^r)^(T/r)≤Real.exp (-(c:ℝ)) := by
  have nonneg : 0≤1-(1/2 : ℝ)^r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have big : (2:ℝ)^r*c≤((T/r : ℕ) : ℝ) := by exact_mod_cast blocks
  have le : (c:ℝ)≤((T/r : ℕ) : ℝ)*(1/2 : ℝ)^r := by
    rw [div_pow,one_pow,mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (c:ℝ)] using big)
  apply (pow_le_pow_left₀ nonneg (Real.one_sub_le_exp_neg _) _).trans
  rw [←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

theorem logarithmic_run_error {T : ℕ} (hr : 0<hitLength T) :
    runError T (hitLength T) (missLength T)≤
      Real.exp (-((logLength T+1:ℕ):ℝ))+1/((logLength T+1:ℕ):ℝ) := by
  let n := logLength T
  let u := logAllowance T
  let r := hitLength T
  let s := missLength T
  have uhi : n+1≤2^u := Nat.le_pow_clog (by decide) _
  have cut : 2*u≤n := by change 0<n-2*u at hr;omega
  have split : r+(u+u)=n := by change (n-2*u)+(u+u)=n;omega
  have rt : r≤n+1 := by change n-2*u≤n+1;omega
  have posT : T≠0 := by rintro rfl;norm_num [hitLength,logAllowance,logLength] at hr
  have powle : 2^n≤T := Nat.pow_log_le_self 2 posT
  have counts : 2^r*(n+1)≤T/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    calc
      _=2^r*((n+1)*r) := Nat.mul_assoc _ _ _
      _≤2^r*(2^u*2^u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul uhi (rt.trans uhi))
      _=2^n := by rw [←pow_add,←pow_add,split]
      _≤T := powle
  have up : T+1-s≤2^(n+1) := by
    have lim := Nat.lt_pow_succ_log_self (by decide : 1<2) T
    change T<2^(n+1) at lim
    omega
  have right : ((T+1-s : ℕ):ℝ)*(1/2 : ℝ)^s ≤ 1/((n+1:ℕ):ℝ) := by
    have pos : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) pos,one_mul]
    have nn : (T+1-s)*(n+1)≤2^s := by
      have e : s=(n+1)+u := by dsimp [s,missLength,n,u];omega
      exact (Nat.mul_le_mul up uhi).trans_eq (by rw [←pow_add,e])
    exact_mod_cast nn
  exact add_le_add (no_hit_exp counts) right

#print axioms logLength
#print axioms logAllowance
#print axioms hitLength
#print axioms missLength
#print axioms no_hit_exp
#print axioms logarithmic_run_error
end
end Erdos478.CollisionRuns
