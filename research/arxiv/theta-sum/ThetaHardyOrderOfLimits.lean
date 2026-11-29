import ThetaHardySupercritical
import ThetaHardyLatticePrimes

/-! In the genuine prime mean square the two orders of limits give zero and infinity. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyOrderOfLimits
open ThetaHardySupercritical ThetaHardyBinomialResidual ThetaHardyEndpointPowerSaving ThetaNaturalPrimeMeans

def risk (d : ℝ) (k X : ℕ) := primeMean (fun p => discrepancy k d p^2) X

theorem prime_first (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    Tendsto (fun k => limUnder atTop (risk d k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := ThetaHardyLatticePrimes.original hAP hd
  have B : ∀ᶠ k : ℕ in atTop, 0≤limUnder atTop (risk d k) ∧
      limUnder atTop (risk d k)≤C*(k:ℝ)^(-(2*saving/d)) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨v,hv,hb,hl⟩ := h k hk
    have L : Tendsto (risk d k) atTop (𝓝 v) := hl
    simpa only [L.limUnder_eq] using And.intro hv.le hb
  have Z := ((tendsto_rpow_neg_atTop (div_pos (mul_pos (by norm_num : (0:ℝ)<2) saving_pos) hd)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  exact squeeze_zero' (B.mono (fun _ h => h.1)) (B.mono (fun _ h => h.2))
    (by simpa only [Function.comp_apply,mul_zero] using Z)

theorem degree_first {d : ℝ} (hd : 0<d) {X : ℕ} (hX : 3≤X) :
    Tendsto (fun k => risk d k X) atTop atTop := by
  have mem : 3∈Nat.primesLE X := Nat.mem_primesLE.mpr ⟨hX,by decide⟩
  have np : 0<(X.primeCounting:ℝ) := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast card_pos.mpr ⟨3,mem⟩
  have L := fixed_prime hd (p:=3) (by decide) (by decide)
  have S := ((tendsto_pow_atTop (n:=2) (by decide)).comp L).atTop_div_const np
  apply tendsto_atTop_mono _ S
  intro k
  apply div_le_div_of_nonneg_right _ np.le
  exact single_le_sum (fun p _ => sq_nonneg (discrepancy k d p)) mem

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    Tendsto (fun k => limUnder atTop (risk d k)) atTop (𝓝 0) ∧
    ∀ X : ℕ,3≤X → Tendsto (fun k => risk d k X) atTop atTop :=
  ⟨prime_first hAP hd,fun _ hX => degree_first hd hX⟩

#print axioms prime_first
#print axioms degree_first
#print axioms original
end Arxiv.«2501.03234».ThetaHardyOrderOfLimits
