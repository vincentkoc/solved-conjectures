import CrystalCountingAsymptotic

/-! Density-one uniqueness relative to the original crystals, with a power-saving
exception proportion. -/

open Finset Filter Real
open scoped Topology

namespace Arxiv.«1601.03081».CrystalFrequency

theorem relative_rate {N : ℕ} (hN : 35 ≤ N) :
    ((exceptions N).card : ℝ) / (crystals N).card ≤
      (8*coverConstant)*(N:ℝ)^(-(1/12):ℝ) := by
  classical
  let t := (crystals N).card
  have ht : 0 < t := card_pos.mpr ⟨35,mem_filter.mpr
    ⟨mem_range.mpr (by omega),5,7,isCrystalWithComponents_35_5_7⟩⟩
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht
  have xn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have raw : N ≤ (8*t)^3 := by
    have := (next_cubic N).le.trans (cubic_upper t)
    have tt : 1 ≤ t := ht
    calc
      N ≤ 35*(t+1)^3 := this
      _ ≤ 35*(2*t)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ ≤ _ := by nlinarith
  have xle : (N:ℝ)^(1/3:ℝ) ≤ 8*(t:ℝ) := by
    rw [one_div]
    apply (rpow_inv_le_iff_of_pos xn.le (by positivity) (by norm_num)).mpr
    norm_num
    exact_mod_cast raw
  have small : ((exceptions N).card : ℝ) ≤ coverConstant*(N:ℝ)^(1/4:ℝ) :=
    (by exact_mod_cast exception_le_cover N : ((exceptions N).card : ℝ) ≤ (cover N).card).trans
      (cover_estimate (by omega))
  have hC : 0 ≤ coverConstant := by unfold coverConstant; positivity
  have ratio : (N:ℝ)^(-(1/12):ℝ) * (N:ℝ)^(1/3:ℝ) = (N:ℝ)^(1/4:ℝ) := by
    rw [← rpow_add xn]; norm_num
  change _ / (t:ℝ) ≤ _
  apply (div_le_iff₀ htr).mpr
  calc
    _ ≤ coverConstant*((N:ℝ)^(-(1/12):ℝ) * (N:ℝ)^(1/3:ℝ)) := by rw [ratio]; exact small
    _ ≤ coverConstant*((N:ℝ)^(-(1/12):ℝ) * (8*(t:ℝ))) := by gcongr
    _ = _ := by ring

theorem density_one_uniqueness :
    Tendsto (fun N : ℕ => ((exceptions N).card : ℝ) / (crystals N).card) atTop (𝓝 0) := by
  have r := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/12)).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity)
    ((eventually_ge_atTop 35).mono fun N h => relative_rate h)
  simpa using r.const_mul (8*coverConstant)

#print axioms Arxiv.«1601.03081».CrystalFrequency.relative_rate
#print axioms Arxiv.«1601.03081».CrystalFrequency.density_one_uniqueness

end Arxiv.«1601.03081».CrystalFrequency
