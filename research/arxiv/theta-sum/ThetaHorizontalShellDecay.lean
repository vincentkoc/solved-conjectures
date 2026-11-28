import ThetaHorizontalShellSignal

/-! The common reduced classes supporting any signal form a summably thin family of dyadic shells. -/
namespace Arxiv.«2501.03234».ThetaHorizontalShellDecay
open Filter Real ThetaHorizontalThinClasses ThetaHorizontalCommonPeriod ThetaHorizontalBlockMoment
open ThetaHorizontalShellSignal
noncomputable section

theorem absorb {K δ : ℝ} (hK : 0<K) (hδ : 0<δ) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop,K*((k:ℝ)+1)^a≤((2:ℝ)^k)^δ := by
  have hr : 1<(2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  have H := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) a hr).bound
    (show 0<1/(K*(2:ℝ)^a) by positivity)
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k h hk
  change ‖(k:ℝ)^a‖≤(1/(K*(2:ℝ)^a))*‖((2:ℝ)^δ)^k‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
  have he : ((2:ℝ)^δ)^k=((2:ℝ)^k)^δ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm δ,
      Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  rw [he] at h
  have hh : ((k:ℝ)+1)^a≤(2*(k:ℝ))^a := by
    apply pow_le_pow_left₀ (by positivity) _ a
    have : (1:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hbound := mul_le_mul_of_nonneg_left hh hK.le
  rw [mul_pow] at hbound
  have hmul := mul_le_mul_of_nonneg_left h (show 0≤K*(2:ℝ)^a by positivity)
  field_simp at hmul
  nlinarith only [hbound,hmul]

theorem fit : ∀ᶠ k : ℕ in atTop,8*budget k≤2^k := by
  filter_upwards [absorb (K:=8*2^50) (δ:=1) (by norm_num) (by norm_num) 2] with k h
  rw [rpow_one] at h
  unfold budget
  exact_mod_cast (show 8*((2:ℝ)^50*((k:ℝ)+1)^2)≤(2:ℝ)^k by linarith only [h])

theorem decay {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop,fraction k≤((2:ℝ)^k)^(-1+ε) := by
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ];linarith
  obtain ⟨C,hC,H⟩ := divisor_max_le hδ
  let K := 69696*exp 5*C*(2:ℝ)^δ*((2:ℝ)^50)^8
  have hK : 0<K := by dsimp [K];positivity
  filter_upwards [absorb hK hδ 20,fit,eventually_ge_atTop 1] with k hpoly hfit hk
  let X := (2:ℝ)^k
  have hX : 0<X := by dsimp [X];positivity
  have hprop := proportion (X:=2^k) (M:=budget k) (by unfold budget;positivity) hfit
  have hcost := unit_cost hk
  rw [pow_succ,mul_comm (2^k) 2] at hcost
  have hdiv := H (2*2^k) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hdiv
  change (divisorMax (2*2^k):ℝ)≤C*(2*X)^δ at hdiv
  rw [Real.mul_rpow (by norm_num) hX.le] at hdiv
  change fraction k ≤ _ at hprop
  have hbudget : (budget k:ℝ)=(2:ℝ)^50*((k:ℝ)+1)^2 := by norm_num [budget]
  have hnum : fraction k*X≤69696*(exp 5*((k:ℝ)+1)^4)*
      (C*((2:ℝ)^δ*X^δ))*((2:ℝ)^50*((k:ℝ)+1)^2)^8 := by
    rw [←hbudget]
    have h := (le_div_iff₀ hX).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hprop)
    apply h.trans
    rw [mul_div_assoc]
    gcongr
  have hf : fraction k*X≤(K*((k:ℝ)+1)^20)*X^δ := by
    apply hnum.trans_eq
    dsimp [K]
    ring
  have H' := hf.trans (mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hX.le δ))
  change fraction k*X≤X^δ*X^δ at H'
  rw [←Real.rpow_add hX,show δ+δ=ε by dsimp [δ];ring] at H'
  apply le_of_mul_le_mul_right (a:=X) _ hX
  change fraction k*X≤X^(-1+ε)*X
  rw [←Real.rpow_add_one hX.ne',show -1+ε+1=ε by ring]
  exact H'

#print axioms fit
#print axioms decay
end
end Arxiv.«2501.03234».ThetaHorizontalShellDecay
