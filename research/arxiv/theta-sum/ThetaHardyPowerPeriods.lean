import ThetaHardyMomentZeros
import ThetaPeriodMeans

/-! Odd-period rational models for the full signed powered moments of original Hardy rows. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerPeriods
open ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection ThetaSignedExtremeSpectrum
open ThetaExtremeHardyLabels ThetaHardyPowerTail ThetaSignedHardyPower
open ThetaExtremeHardyProgressions ThetaPeriodMeans
open ThetaDiagonal (sign rep)
open ThetaCotangentTriangle (quotientSign reciprocalSign quotient_eq_reciprocal_of_not_dvd)

def rowSign (n : ℕ) (z : ℕ × ℕ) : ℝ := if z.2=1 then 1 else (reciprocalSign n z.2 z.1 : ℝ)
def periodic (H : ℕ) (d : ℝ) (n : ℕ) := ∑ z ∈ labels H, rowSign n z*weight z^(1+d)

lemma abs_sign (n : ℕ) (z : ℕ × ℕ) : |rowSign n z|=1 := by
  unfold rowSign reciprocalSign
  split_ifs <;> norm_num

lemma local_period (z : ℕ × ℕ) : OnMod z.2 (fun n => rowSign n z) := by
  intro n
  simp [rowSign,reciprocalSign,ZMod.natCast_mod]

theorem on_odd_period (H : ℕ) (d : ℝ) : OnMod (oddProduct H) (periodic H d) := by
  intro n
  apply sum_congr rfl
  rintro ⟨u,b⟩ hz
  obtain ⟨_,hb,_,hob,_⟩ := spec.mp hz
  exact congrArg (fun a : ℝ => a*weight (u,b)^(1+d))
    (onMod_lift (member_divides (mem_Icc.mpr hb) hob) (local_period (u,b)) n)

theorem exact {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H) (d : ℝ) :
    model p H d=periodic H d p := by
  apply sum_congr rfl
  rintro ⟨u,b⟩ hz
  obtain ⟨hu,hb,hou,hob,hc,_⟩ := spec.mp hz
  have hHp := hH.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have hup := hu.2.trans_lt hHp
  have hbp := hb.2.trans_lt hHp
  have he : sign (slope p u b)=quotientSign p b u := by
    have hcoe : (slope p u b : ZMod p)=(u : ZMod p)/b := by
      unfold ThetaExtremeHardyLabels.slope
      rw [Units.val_div_eq_div_val,unit_coe hu.1 hup,unit_coe hb.1 hbp]
    unfold ThetaDiagonal.sign rep quotientSign
    rw [hcoe]
  rw [he]
  unfold rowSign
  by_cases h : b=1
  · subst b
    simp [quotientSign,ZMod.val_natCast_of_lt hup,hou]
  · have hdv : ¬b∣u := by intro h';have := Nat.gcd_eq_right h';omega
    rw [quotient_eq_reciprocal_of_not_dvd hp hob hou hdv hbp hup]
    simp [h]

theorem uniform {d : ℝ} (hd : 0<d) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, ∀ H ≥ K, 0<H → ∀ᶠ p : ℕ in atTop, p.Prime → p%2=1 →
      |moment p d-periodic H d p|<ε := by
  obtain ⟨K,hK⟩ := approximation hd hε
  refine ⟨K,?_⟩
  intro H hH hpos
  filter_upwards [hK H hH,eventually_eligible hpos] with p h he hp ho
  let : Fact p.Prime := ⟨hp⟩
  rw [← exact ho he]
  exact h hp ho

#print axioms on_odd_period
#print axioms exact
#print axioms uniform
end Arxiv.«2501.03234».ThetaHardyPowerPeriods
