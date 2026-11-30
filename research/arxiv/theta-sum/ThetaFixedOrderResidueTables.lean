import ThetaFixedOrderConductorPacking
import ThetaHardyAdditivePeriods
import Mathlib.NumberTheory.Chebyshev

/-! Fourier support for sums of tables reading at most a prescribed number of bounded residue coordinates. -/
noncomputable section
open Finset Complex DirichletCharacter
namespace Arxiv.«2501.03234».ThetaFixedOrderResidueTables
open ThetaFixedOrderConductorPacking (fits)
open ThetaPeriodMeans (OnMod)
open ThetaVarianceExhaustion (transform)

abbrev level := Nat.lcmUpto
local instance (H : ℕ) : NeZero (level H) := ⟨Nat.lcmUpto_ne_zero _⟩
def periods (r H : ℕ) : Finset ℕ := by classical exact (level H).divisors.filter (fits r H)
def model (r H : ℕ) (g : ℕ → ℕ → ℝ) (p : ℕ) := ∑ d∈periods r H,g d p
def periodic (r H : ℕ) (g : ℕ → ℕ → ℝ) := ∀ d∈periods r H,OnMod d (g d)

lemma divisor {r H d q : ℕ} (h : fits r H d) (e : q∣d) : fits r H q := by
  obtain ⟨u,n,b,dv⟩ := h
  exact ⟨u,n,b,e.trans dv⟩

lemma level_dvd {r H q : ℕ} (h : fits r H q) : q∣level H := by
  obtain ⟨u,_,b,dv⟩ := h
  exact dv.trans (lcm_dvd (fun a m => dvd_lcm (f:=id) (mem_Icc.mpr (b a (List.mem_toFinset.mp m)))))

theorem mem_periods {r H q : ℕ} : q∈periods r H ↔ fits r H q := by
  classical
  simp only [periods,mem_filter,Nat.mem_divisors]
  exact ⟨And.right,fun h => ⟨⟨level_dvd h,Nat.lcmUpto_ne_zero _⟩,h⟩⟩

theorem on_mod {r H : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic r H g) : OnMod (level H) (model r H g) := by
  intro p
  exact sum_congr rfl (fun d m => ThetaPeriodMeans.onMod_lift (level_dvd (mem_periods.mp m)) (hg d m) p)

theorem support {r H : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic r H g) (χ : DirichletCharacter ℂ (level H))
    (miss : ¬fits r H χ.conductor) : transform (level H) (model r H g) χ=0 := by
  classical
  have e : transform (level H) (model r H g) χ=∑ d∈periods r H,transform (level H) (g d) χ := by
    unfold transform model
    simp only [ofReal_sum,sum_mul,←sum_div]
    rw [sum_comm]
  rw [e]
  apply sum_eq_zero
  intro d m
  have fit := mem_periods.mp m
  have dv := level_dvd fit
  exact ThetaHardyAdditivePeriods.vanishes dv (Nat.pos_of_dvd_of_pos dv (Nat.lcmUpto_pos _)) χ
    (fun e => miss (divisor fit e)) (hg d m)

end Arxiv.«2501.03234».ThetaFixedOrderResidueTables
#print axioms Arxiv.«2501.03234».ThetaFixedOrderResidueTables.support
