import ThetaHardyLacunaryConcentration
import ThetaHardyAtomlessDegrees

/-! The prime-coordinate contraction gives a positive Hölder exponent for every signed Hardy law. -/
noncomputable section
open Filter Topology Real MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyAllDegreeHolder
open ThetaHardyOrbitEscape ThetaHardyLacunaryConcentration ThetaProfiniteUnits
open ThetaHardyFlipTerms ThetaHardyFlipConcentration ThetaHardyPowerFunction
open ThetaHardyCollisionDegrees ThetaHardyAtomlessDegrees

def exponent (d : ℝ) := log (fraction d)/log (mesh d)

lemma mesh_pos (d : ℝ) : 0 < mesh d := by
  have h : 0 < (stride d:ℝ) := by exact_mod_cast (show 0 < stride d by have := stride_two d;omega)
  unfold mesh
  positivity
lemma mesh_lt {d : ℝ} (hd : 0 < d) : mesh d<1 := by
  have h : (2:ℝ) ≤ stride d := by exact_mod_cast stride_two d
  exact rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) (by linarith)
lemma exp_pos {d : ℝ} (hd : 0 < d) : 0 < exponent d :=
  div_pos_of_neg_of_neg (log_neg (fraction_pos d) (fraction_lt d)) (log_neg (mesh_pos d) (mesh_lt hd))
lemma calibrated {d : ℝ} (hd : 0 < d) : mesh d^exponent d=fraction d := by
  rw [exponent,rpow_def_of_pos (mesh_pos d)]
  have h := (log_neg (mesh_pos d) (mesh_lt hd)).ne
  rw [mul_div_cancel₀ _ h,exp_log (fraction_pos d)]

theorem holder {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ,0 < C ∧ ∀ t r : ℝ,0 ≤ r → mass d t r ≤ C*r^exponent d := by
  obtain ⟨b,hb,H⟩ := geometric hd
  let R := rad d b
  have Rpos : 0 < R := div_pos (scale_pos hb d) (by norm_num)
  have ep := exp_pos hd
  have fp := fraction_pos d
  have fl := fraction_lt d
  refine ⟨(fraction d)⁻¹/R^exponent d,by positivity,?_⟩
  intro t r hr
  have scaled : mass d t r ≤ (fraction d)⁻¹*(r/R)^exponent d := by
    rcases hr.eq_or_lt with h|rp
    · subst r
      rw [zero_div,zero_rpow ep.ne',mul_zero]
      apply le_of_tendsto_of_tendsto' (f:=fun _ : ℕ => mass d t 0) tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one fp.le fl)
      intro n
      exact (mono (show 0 ≤ rad d b*mesh d^n from mul_nonneg Rpos.le (pow_pos (mesh_pos _) _).le) d t).trans (H t n)
    have x := div_pos rp Rpos
    by_cases hx : r/R ≤ 1
    · obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one x hx (mesh_pos d) (mesh_lt hd)
      have hi' : r ≤ R*mesh d^n := (div_le_iff₀ Rpos).mp hi |>.trans_eq (mul_comm ..)
      have M := (mono hi' d t).trans (H t n)
      have L := rpow_le_rpow (pow_pos (mesh_pos d) _).le lo.le ep.le
      rw [←rpow_pow_comm (mesh_pos _).le,calibrated hd,pow_succ] at L
      exact M.trans ((le_div_iff₀ fp).mpr L |>.trans_eq (by ring))
    · have u := Real.one_le_rpow (le_of_not_ge hx) ep.le
      have m : mass d t r ≤ 1 := by simp [mass]
      have fi : 1 ≤ (fraction d)⁻¹ := (one_le_inv₀ fp).mpr fl.le
      exact m.trans (one_le_mul_of_one_le_of_one_le fi u)
  rw [Real.div_rpow hr Rpos.le] at scaled
  exact scaled.trans_eq (by ring)

theorem outside {d : ℝ} (hd : 0 < d) : d∉exceptional := by
  obtain ⟨C,_,H⟩ := holder hd
  have singleton (t : ℝ) : haar (mark d ⁻¹' {t})=0 := by
    have eq : (mark d ⁻¹' {t})=event d t 0 := by ext x;simp [event,abs_nonpos_iff,sub_eq_zero]
    rw [eq]
    by_contra hh
    have m : 0 < mass d t 0 := ENNReal.toReal_pos hh (measure_ne_top _ _)
    have h := H t 0 le_rfl
    rw [zero_rpow (exp_pos hd).ne',mul_zero] at h
    exact m.not_ge h
  have hz : haar.prod haar (equalValues d)=0 := by
    apply Measure.measure_prod_null_of_ae_null (ThetaHardyCollisionDegrees.meas hd)
    refine Eventually.of_forall fun x => ?_
    have eq : Prod.mk x ⁻¹' equalValues d=mark d ⁻¹' {mark d x} := by ext y;simp [equalValues,eq_comm]
    change haar (Prod.mk x ⁻¹' equalValues d)=0
    rw [eq,singleton]
  intro he
  have h := he.2
  change 0 < (haar.prod haar (equalValues d)).toReal at h
  simp [hz] at h

theorem empty : exceptional=∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => outside h.1 h

#print axioms exp_pos
#print axioms holder
#print axioms empty
end Arxiv.«2501.03234».ThetaHardyAllDegreeHolder
