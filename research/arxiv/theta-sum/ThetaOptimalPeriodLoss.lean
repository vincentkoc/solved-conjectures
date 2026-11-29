import ThetaPrimePeriodPrices
import ThetaPeriodBudgetCalibration

/-! Sharp constant for the least missing conductor variance under a period budget. -/
namespace Arxiv.«2501.03234».ThetaOptimalPeriodLoss
open Finset Filter Topology Real ThetaPeriodPrimeExchange ThetaPrimeDivisibleMass ThetaDisjointPrimeCofactors
open ThetaBudgetOmittedPrimes ThetaPeriodBudgetCalibration ThetaNaturalPrimeMeans ThetaPrimePeriodPrices
noncomputable section

def periods (B : ℕ) := Icc 1 (max 1 B)
def errors (B : ℕ) := (periods B).image missing
theorem inhabited (B : ℕ) : (errors B).Nonempty := ⟨missing 1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,le_max_left ..⟩,rfl⟩⟩
def best (B : ℕ) := (errors B).min' (inhabited B)

theorem bounds {B : ℕ} (hb : 0 < B) :
    (∀ m : ℕ, 0 < m → m ≤ B → best B ≤ missing m) ∧
    ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ missing m=best B := by
  have e := max_eq_right (show 1 ≤ B by omega)
  constructor
  · intro m hm hM
    exact min'_le _ _ (mem_image.mpr ⟨m,mem_Icc.mpr ⟨hm,hM.trans (le_max_right ..)⟩,rfl⟩)
  · obtain ⟨m,hm,h⟩ := mem_image.mp ((errors B).min'_mem (inhabited B))
    obtain ⟨hh,hM⟩ := mem_Icc.mp hm
    exact ⟨m,hh,e ▸ hM,h⟩

theorem original (hAP : ProgressionMangoldt) :
    Tendsto (fun B => price B*best B) atTop (𝓝 constantSum) := by
  have D := ThetaPrimeDivisibleMass.positive
  have price_pos {B : ℕ} (h : 1 < log B) : 0 < price B := mul_pos (by linarith) (log_pos h)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨c,hc,hcD⟩ := exists_between (max_lt hx D)
    obtain ⟨z,hz,hzc⟩ := exists_between hc
    have zp : 0 < z := (le_max_right ..).trans_lt hz
    have cp : 0 < c := zp.trans hzc
    let a := c/z
    have ha : 1 < a := (one_lt_div zp).mpr hzc
    have hap := zero_lt_one.trans ha
    obtain ⟨T,low⟩ := uniform_lower hAP cp hcD
    have K := (cost_limit hap (prices hAP T).1).eventually_const_lt ha
    have V := (budget_limit hap (unit_tail hAP).2).const_mul c
    have e : c*(1/a)=z := by dsimp [a];field_simp
    rw [e] at V
    filter_upwards [V.eventually_const_lt ((le_max_left ..).trans_lt hz),K,
      (index_top hap).eventually (eventually_ge_atTop T),(index_top hap).eventually (eventually_gt_atTop (1:ℕ)),
      log_top.eventually (eventually_gt_atTop (1:ℝ)),eventually_gt_atTop (0:ℕ)] with B v k t h hlog hb
    obtain ⟨m,hm,hM,he⟩ := (bounds hb).2
    have hprice := ((one_lt_div (by linarith : 0 < log B)).mp k).le
    have logm := log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hM)
    have le := low _ t h m hm (logm.trans hprice)
    change x < c*(price B*largeTail (index a B)) at v
    rw [←he]
    exact v.trans_le (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left le (price_pos hlog).le)
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := exists_between hx
    have zp := D.trans hz
    let a := constantSum/z
    have hap : 0 < a := div_pos D zp
    have ha : a < 1 := (div_lt_one zp).mpr hz
    have K := (cost_limit hap (prices hAP 0).2).eventually_lt_const ha
    have V := budget_limit hap (ThetaLCMPredictionLimit.original hAP)
    have e : constantSum/a=z := by dsimp [a];field_simp
    rw [e] at V
    filter_upwards [V.eventually_lt_const hzx,K,log_top.eventually (eventually_gt_atTop (1:ℝ)),
      eventually_gt_atTop (0:ℕ)] with B v k hlog hb
    let m := Nat.lcmUpto (index a B)
    have lm : log m ≤ log B := ((div_lt_one (by linarith : 0 < log B)).mp k).le
    have hM : m ≤ B := by exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) (Nat.cast_pos.mpr hb)).mp lm
    exact ((mul_le_mul_of_nonneg_left ((bounds hb).1 m (Nat.lcmUpto_pos _) hM) (price_pos hlog).le)).trans_lt v

#print axioms bounds
#print axioms original
end
end Arxiv.«2501.03234».ThetaOptimalPeriodLoss
