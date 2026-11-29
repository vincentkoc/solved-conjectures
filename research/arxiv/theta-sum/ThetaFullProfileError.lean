import ThetaAllMultiplesProfile
import ThetaFullCotangentRow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrability of the full-multiple defect in the dilation identity. -/
namespace Arxiv.«2501.03234».ThetaFullProfileError
open Filter Set Finset Real MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile
open scoped Topology
noncomputable section

theorem near_zero : ∃ B : ℝ,0<B ∧ ∀ x : ℝ,0<x → x≤1/2 → |error x|≤B := by
  obtain ⟨B,hB,H⟩ := ThetaFullCotangentRow.scaled
  refine ⟨B,hB,?_⟩
  intro x hx hhalf
  let y := x/L
  let m := ⌊1/x⌋₊
  have hL : 0<L := by dsimp [L];positivity
  have hy : 0<y := div_pos hx hL
  have hy' : y=π*x/2 := by dsimp [y,L];field_simp
  have hm := (Nat.floor_eq_iff (n:=m) (by positivity : 0≤1/x)).mp rfl
  have h₁ := (le_div_iff₀ hx).mp hm.1
  have h₂ := (div_lt_iff₀ hx).mp hm.2
  have hsmall : y≤π/4 := by rw [hy'];nlinarith only [mul_le_mul_of_nonneg_left hhalf pi_pos.le]
  have hgap : |((m:ℝ)+1/2)*y-π/2|≤y/2 := by
    rw [hy',abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₁ pi_pos.le,mul_le_mul_of_nonneg_left h₂.le pi_pos.le]
  have he := H m y hy hsmall hgap
  have hid : allRows x=ThetaFullCotangentRow.sampled m y := by
    rw [show allRows x=∑ n∈range m,kernel (((n:ℝ)+1)*x) from (hasSum_full hx h₂.le).tsum_eq]
    apply sum_congr rfl;intro n hn
    have hn' : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show n+1≤ m from Finset.mem_range.mp hn)
    have hxn := (mul_le_mul_of_nonneg_right hn' hx.le).trans h₁
    unfold kernel;rw [min_eq_left hxn,hy'];congr 2 <;> ring
  rw [←hid] at he
  have hlog : log y=log x-log L := log_div hx.ne' hL.ne'
  have hid' : y^2*error x=y*allRows x-(eulerMascheroniConstant-log y) := by
    unfold error fullMain;rw [hlog];dsimp only [y];field_simp;ring
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hy)).mp
  calc
    _ = |y^2*error x| := by rw [abs_mul,abs_of_pos (sq_pos_of_pos hy)]
    _ = |y*allRows x-(eulerMascheroniConstant-log y)| := by rw [hid']
    _ ≤ B*y^2 := he
    _ = _ := by ring


private theorem main_tail {x : ℝ} (hx : 1≤x) :
    |fullMain x|≤(L^2*(|eulerMascheroniConstant+log L|+2))*x^(-(3/2:ℝ)) := by
  have hx' : 0<x := by linarith
  have hs : 1≤√x := by simpa using sqrt_le_sqrt hx
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hx')
  rw [log_sqrt hx'.le] at hl
  have he : |eulerMascheroniConstant+log L-log x|≤(|eulerMascheroniConstant+log L|+2)*√x := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (log_nonneg hx)]
    nlinarith only [hl,mul_le_mul_of_nonneg_left hs (abs_nonneg (eulerMascheroniConstant+log L))]
  have hw : (x^2)⁻¹*√x=x^(-(3/2:ℝ)) := by
    rw [sqrt_eq_rpow,←rpow_natCast x 2,←rpow_neg hx'.le,←rpow_add hx'];norm_num
  unfold fullMain;rw [abs_mul,abs_of_nonneg (by positivity : 0≤L^2/x^2)]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [←hw];ring

theorem integrable : IntegrableOn error (Ioi 0) := by
  obtain ⟨B,hB,H⟩ := near_zero
  have hc {x : ℝ} (hx : 0<x) : ContinuousAt error x := by
    have hh := continuous_full hx
    unfold error fullMain;fun_prop (disch := positivity)
  have hc' : ContinuousOn error (Ioi 0) := fun x hx => (hc hx).continuousWithinAt
  have h₁ : IntegrableOn error (Ioc 0 (1/2)) := by
    apply (integrableOn_const (C:=B) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).mono'
      ((hc'.mono (fun _ h => h.1)).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs];exact H x hx.1 hx.2
  have h₂ : IntegrableOn error (Icc (1/2) 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro x hx;exact (hc (by linarith only [hx.1])).continuousWithinAt
  have h₃ : IntegrableOn error (Ioi 1) := by
    let A := L^2*(|eulerMascheroniConstant+log L|+2)
    have ht := (integrableOn_Ioi_rpow_of_lt (show -(3/2:ℝ)< -1 by norm_num) zero_lt_one).const_mul A
    apply ht.mono' ((hc'.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx' : 1<x := hx
    have he : allRows x=0 := by
      simpa [allRows] using (hasSum_full (N:=0) (zero_lt_one.trans hx') (by simpa using hx'.le)).tsum_eq
    rw [Real.norm_eq_abs,error,he,mul_zero,zero_sub,abs_neg]
    exact main_tail hx'.le
  have hs : Set.Ioc (0:ℝ) (1/2) ∪ Set.Icc (1/2) 1 ∪ Set.Ioi 1=Set.Ioi 0 := by
    ext x;simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Icc,Set.mem_Ioi];grind
  rw [←hs];exact (h₁.union h₂).union h₃

#print axioms near_zero
#print axioms integrable
end
end Arxiv.«2501.03234».ThetaFullProfileError
