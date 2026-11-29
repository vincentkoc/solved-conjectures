import ThetaHardySparseEnvelope
import ThetaHardyBinomialSamples
import ThetaHardyCrossoverRows

/-! Uniform absolute boundedness of the full Haar predictor at spacings bounded below relative to log(k+1). -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardySparseModels
open ThetaHardySparseEnvelope ThetaHardyBinomialSamples ThetaHardyBinomialWeights ThetaHardyEndpointWeights
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerTail ThetaHardyPowerPeriods ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum

def factor (z : ℕ×ℕ) (x : G) := (if primitive z then cylindrical z x else 0)-
  (if primitive z ∧ z.2=1 then 1 else 0)

lemma factor_le (z : ℕ×ℕ) (x : G) : |factor z x|≤2 := by
  have h : |cylindrical z x|=1 := abs_sign _ _
  unfold factor
  split_ifs <;> simp_all
  exact (abs_sub ..).trans (by rw [h];norm_num)

lemma summand_eq (s : ℝ) (z : ℕ×ℕ) (x : G) :
    summand s z x=factor z x*(ThetaSignedExtremeSpectrum.weight z)^(1+s) := by
  unfold summand ThetaHardyPowerFunction.term aTerm factor
  split_ifs <;> ring

lemma point_le_one (z : ℕ×ℕ) : ThetaSignedExtremeSpectrum.weight z≤1 := by
  unfold ThetaSignedExtremeSpectrum.weight
  by_cases h : z.1*z.2=0
  · simp [h]
  · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) |>.trans_eq (by norm_num)

lemma response_eq {d : ℝ} (hd : 0<d) (k : ℕ) (z : ℕ×ℕ) (x : G) :
    ∑ j∈range k,coefficient k j*summand (degree d j) z x=
    factor z x*ThetaSignedExtremeSpectrum.weight z*response k ((ThetaSignedExtremeSpectrum.weight z)^d) := by
  let w := ThetaSignedExtremeSpectrum.weight z
  have wp := weight_nonneg z
  have a (j : ℕ) : w^(1+degree d j)=w*(w^d)^(j+1) := by
    by_cases wz : w=0
    · rw [wz,zero_rpow (by linarith only [degree_pos hd j] : 1+degree d j≠0),zero_mul]
    have wh : 0<w := lt_of_le_of_ne wp (Ne.symm wz)
    rw [rpow_add wh,rpow_one,degree,mul_comm (↑(j+1):ℝ) d,rpow_mul wp,rpow_natCast]
  simp_rw [summand_eq]
  change (∑ j∈range k,coefficient k j*(factor z x*w^(1+degree d j)))=_
  simp_rw [a]
  rw [response,←ThetaHardyCrossoverRows.binomial,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem total {δ : ℝ} (hδ : 0<δ) : ∃ B : ℝ,0≤B ∧
    ∀ {k : ℕ},0<k → ∀ {d : ℝ},δ*log ((k:ℝ)+1)≤d → ∀ x : G,|model k d x|≤B := by
  let s := exponent δ
  have sp : 0<s := positive hδ
  let T (z : ℕ×ℕ) := 4*(ThetaSignedExtremeSpectrum.weight z)^(1+s)
  have sumT : Summable T := (summable_weights sp).mul_left 4
  refine ⟨∑' z,T z,tsum_nonneg (fun z => mul_nonneg (by norm_num) (rpow_nonneg (weight_nonneg z) _)),?_⟩
  intro k hk d h x
  have hd : 0<d := (mul_pos hδ (log_pos (by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)] : (1:ℝ)<k+1))).trans_le h
  let F j z := coefficient k j*summand (degree d j) z x
  have S (j : ℕ) : HasSum (F j) (coefficient k j*(mark (degree d j) x-center (degree d j))) :=
    ((summable_term (degree_pos hd j) x).hasSum.sub (summable_center (degree_pos hd j)).hasSum).mul_left _
  have all := hasSum_sum (s:=range k) (fun j _ => S j)
  change HasSum (fun z => ∑ j∈range k,F j z) (model k d x) at all
  rw [←all.tsum_eq,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm all.summable.norm).trans
  apply all.summable.norm.tsum_le_tsum _ sumT
  intro z
  let w := ThetaSignedExtremeSpectrum.weight z
  have wp := weight_nonneg z
  have wl := point_le_one z
  have b := majorant hk hδ h wp wl
  have bn := (elementary k (rpow_nonneg wp d) (rpow_le_one wp wl hd.le)).1
  change ‖∑ j∈range k,coefficient k j*summand (degree d j) z x‖≤_
  rw [response_eq hd,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg wp,abs_of_nonneg bn]
  have eq : w*w^s=w^(1+s) := by
    by_cases hz : w=0
    · rw [hz,zero_mul,zero_rpow (by linarith : 1+s≠0)]
    rw [rpow_add (lt_of_le_of_ne wp (Ne.symm hz)),rpow_one]
  change |factor z x| *w*response k (w^d)≤4*w^(1+s)
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (factor_le z x) wp) b bn (by positivity)).trans_eq
  rw [←eq]
  ring

#print axioms response_eq
#print axioms total
end Arxiv.«2501.03234».ThetaHardySparseModels
