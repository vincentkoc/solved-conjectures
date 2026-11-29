import ThetaNumeratorHeightScale
import ThetaPrimeSupportScale
import ThetaBoundedOrderPrimes

/-! Multiplicative-order cutoffs compatible with the two different divisor costs. -/
namespace Arxiv.«2501.03234».ThetaTwoOrderScales
open Filter Real ThetaNumeratorHeightScale ThetaUniformNumeratorColumns
noncomputable section

def rowHeight (p : ℕ) := ⌊exp (√(log (p:ℝ))/8192)⌋₊
def colHeight (c : ℝ) (p : ℕ) := ⌊exp (c*reach p/4)⌋₊
def colBudget (c : ℝ) (p : ℕ) := ⌈exp (c*reach p)⌉₊

private theorem logs {b c : ℝ} (hb : 0<b) (hc : 0<c) :
    ∀ᶠ p : ℕ in atTop, log (log (p:ℝ))≤c*(log (p:ℝ))^b := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop hb).bound hc),ht.eventually_ge_atTop 1] with p h hp
  change 1≤log (p:ℝ) at hp
  change ‖log (log (p:ℝ))‖≤c*‖(log (p:ℝ))^b‖ at h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hp),
    abs_of_nonneg (rpow_nonneg (by linarith : 0≤log (p:ℝ)) b)] using h

private theorem fits {u a : ℝ} (hu : 1≤u) (ha : 4≤a) (hlog : log u≤a/8) :
    2*(⌊exp (a/4)⌋₊:ℝ)^2*u^2 ≤ exp a := by
  have hr := Nat.floor_le (exp_pos (a/4)).le
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg ⌊exp (a/4)⌋₊) hr 2
  have hu₀ : 0<u := by linarith
  have h₂ : (2:ℝ)≤exp (a/4) := by linarith only [add_one_le_exp (a/4),ha]
  have hU : u≤exp (a/8) := by simpa only [exp_log hu₀] using exp_le_exp.mpr hlog
  calc _ ≤ exp (a/4)*(exp (a/4))^2*(exp (a/8))^2 := by gcongr
       _ = exp a := by rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add];norm_num;ring_nf

theorem row : ∀ᶠ p : ℕ in atTop,
    ((ThetaBoundedOrderPrimes.bad p (rowHeight p)).card:ℝ)≤ThetaPrimeSupportScale.capacity p := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logs (b:=1/2) (c:=1/16384) (by norm_num) (by norm_num),
    ht.eventually_ge_atTop 1,(tendsto_sqrt_atTop.comp ht).eventually_ge_atTop 8192,
    eventually_gt_atTop (1:ℕ)] with p h hu hh hp
  let u := log (p:ℝ)
  change 1≤u at hu
  change 8192≤√u at hh
  rw [←sqrt_eq_rpow] at h
  have hfit := fits hu (show 4≤√u/2048 by linarith) (show log u≤√u/2048/8 by linarith only [h])
  have he : √u/2048/4=√u/8192 := by ring
  rw [he] at hfit
  apply (ThetaBoundedOrderPrimes.card hp _).trans
  change 2*((rowHeight p:ℕ):ℝ)^2*u≤_
  apply le_trans _ hfit
  change 2*((rowHeight p:ℕ):ℝ)^2*u≤2*((rowHeight p:ℕ):ℝ)^2*u^2
  gcongr
  nlinarith

theorem col {c : ℝ} (hc : 0<c) : ∀ᶠ p : ℕ in atTop,
    0<colBudget c p ∧ 1≤log (colBudget c p:ℝ) ∧
    ((ThetaBoundedOrderPrimes.bad p (colHeight c p)).card:ℝ)*log (p:ℝ)≤(colBudget c p:ℝ) ∧
    2+32*log (colBudget c p:ℝ)≤66*(c*reach p) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logs (b:=1/6) (c:=1) (by norm_num) (by norm_num),
    dominates (b:=1/6) (c:=c/8) (by norm_num) (by positivity),ht.eventually_ge_atTop 1,
    top.eventually_ge_atTop (4/c),eventually_gt_atTop (1:ℕ)] with p h hd hu hr hp
  let a := c*reach p
  change 1≤log (p:ℝ) at hu
  have ha : 4≤a := by dsimp [a];simpa [mul_comm] using (div_le_iff₀ hc).mp hr
  have hfit := fits hu ha (show log (log (p:ℝ))≤a/8 by dsimp [a];linarith only [h,hd])
  have he : exp a ≤ (colBudget c p:ℝ) := Nat.le_ceil _
  have hy := (exp_pos _).trans_le he
  have hl : a≤log (colBudget c p:ℝ) := by simpa using log_le_log (exp_pos _) he
  have hceil : (colBudget c p:ℝ)<exp a+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have ha' : 1≤exp a := one_le_exp (by linarith)
  have hx : (colBudget c p:ℝ)≤exp (a+1) := by
    rw [exp_add]
    have h₂ : 2≤exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
    linarith only [hceil,ha',mul_le_mul_of_nonneg_left h₂ (exp_pos a).le]
  have hl' : log (colBudget c p:ℝ)≤a+1 := by simpa using log_le_log hy hx
  refine ⟨by exact_mod_cast hy,by linarith,?_,by change _≤66*a;linarith⟩
  apply (mul_le_mul_of_nonneg_right (ThetaBoundedOrderPrimes.card hp _) (by linarith only [hu])).trans
  apply le_trans _ (hfit.trans he)
  change 2*(colHeight c p:ℝ)^2*log (p:ℝ)*log (p:ℝ)≤2*(colHeight c p:ℝ)^2*(log (p:ℝ))^2
  ring_nf
  rfl

#print axioms row
#print axioms col
end
end Arxiv.«2501.03234».ThetaTwoOrderScales
