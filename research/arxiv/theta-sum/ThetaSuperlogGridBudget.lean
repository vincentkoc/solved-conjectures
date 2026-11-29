import ThetaSlowReturnParameters

/-! Explicit superlogarithmic depth and margin estimate at p=exp(x²). -/
noncomputable section
open Set Filter Finset Topology Real
namespace Arxiv.«2501.03234».ThetaSuperlogGridBudget
open ThetaSlowReturnParameters ThetaPrefixCylinderMoment ThetaPrefixWordMass

def smoothDepth (x : ℝ) := x^2*log x/(2*cost)
def margin (x : ℝ) := (8/cost)*x^2/exp (x/2)
def width (x : ℝ) := 1/(2*exp (x^2)) + margin x

theorem time_bound {x : ℝ} (hx : 4 ≤ x) {n : ℕ} (hn : n ≤ limitDepth x) : rate x*(n : ℝ) ≤ x/2 := by
  have hp : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hfloor : (n : ℝ) ≤ smoothDepth x := (Nat.cast_le.mpr hn).trans
    (Nat.floor_le (div_nonneg (mul_nonneg (sq_nonneg _) hl.le) (by linarith only [cost_pos])))
  apply (mul_le_mul_of_nonneg_left hfloor (rate_pos (by linarith : 1<x)).le).trans_eq
  unfold rate ThetaSlowReturnParameters.slope deficit smoothDepth
  field_simp [cost_pos.ne',hl.ne',hp.ne']
  <;> ring

theorem effective {x : ℝ} (hx : 4 ≤ x) (hl : cost ≤ log x) (n : ℕ) (hn : n ≤ limitDepth x) :
    ∃ V : ℝ, (∀ K : ℕ, (∑ w : Word K n, (len (cell w))^(1-deficit x)) ≤ V) ∧
      (2/exp (x^2))^(deficit x)*V ≤ margin x := by
  refine ⟨(4/rate x)*exp (rate x*(n : ℝ)),fun K => varying_pressure hx hl K n,?_⟩
  have hp : 0 < x := by linarith
  have hlog := log_pos (by linarith : 1 < x)
  have hd : deficit x ≤ 1 := (inv_le_one₀ hp).mpr (by linarith)
  have h₂ : (2 : ℝ)^(deficit x) ≤ 2 := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd
  have hpow : (2/exp (x^2))^(deficit x) ≤ 2/exp x := by
    rw [div_rpow (by norm_num) (exp_pos _).le,rpow_def_of_pos (exp_pos _),log_exp,
      show x^2*deficit x = x by unfold deficit; field_simp]
    exact div_le_div_of_nonneg_right h₂ (exp_pos _).le
  have hr := rate_pos (by linarith : 1 < x)
  have hV := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (time_bound hx hn)) (show 0 ≤ 4/rate x by positivity)
  apply (mul_le_mul hpow hV (by positivity) (by positivity)).trans
  have hratio : 4/rate x = 4*x*log x/cost := by unfold rate ThetaSlowReturnParameters.slope deficit; field_simp
  rw [hratio,show exp x = exp (x/2)*exp (x/2) by rw [← exp_add]; congr 1; ring]
  apply (show 2/(exp (x/2)*exp (x/2))*(4*x*log x/cost*exp (x/2)) =
      (8/cost)*x*log x/exp (x/2) by field_simp; ring).le.trans
  unfold margin
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (show 0 ≤ 8/cost*x from mul_nonneg (div_nonneg (by norm_num) cost_pos.le) hp.le)
  nlinarith only [he,show 0 ≤ (8/cost)*x from mul_nonneg (div_nonneg (by norm_num) cost_pos.le) hp.le]

theorem small_error : Tendsto (fun x : ℝ => (limitDepth x : ℝ)*width x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h₃ := ((isLittleO_pow_exp_atTop (n := 3)).tendsto_div_nhds_zero.comp ht).const_mul (4/cost)
  have h₅ := ((isLittleO_pow_exp_atTop (n := 5)).tendsto_div_nhds_zero.comp ht).const_mul (128/cost^2)
  have h := h₃.add h₅
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun x => mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (by positivity) (div_nonneg (mul_nonneg (div_nonneg (by norm_num) cost_pos.le) (sq_nonneg _)) (exp_pos _).le))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hp : 0 < x := by linarith
  have hl := log_pos (by linarith : 1<x)
  have hT : (limitDepth x : ℝ) ≤ x^3/(2*cost) := by
    apply (Nat.floor_le (div_nonneg (mul_nonneg (sq_nonneg _) hl.le) (by linarith only [cost_pos]))).trans
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (show log x ≤ x by linarith only [log_le_sub_one_of_pos hp]) (sq_nonneg x)).trans_eq (by ring)) (by linarith only [cost_pos])
  have he : 1/(2*exp (x^2)) ≤ 1/exp (x/2) := by
    apply div_le_div_of_nonneg_left zero_le_one (exp_pos _)
    have h := exp_le_exp.mpr (show x/2 ≤ x^2 by nlinarith only [mul_nonneg hp.le (by linarith : 0 ≤ x-1)])
    linarith only [h,exp_pos (x^2)]
  have hw : width x ≤ margin x + 1/exp (x/2) := by unfold width; linarith only [he]
  have hraw := mul_le_mul hT hw (show 0 ≤ width x from
     add_nonneg (by positivity) (div_nonneg (mul_nonneg (div_nonneg (by norm_num) cost_pos.le) (sq_nonneg _)) (exp_pos _).le))
     (div_nonneg (by positivity) (by linarith only [cost_pos]))
  apply hraw.trans_eq
  simp only [Function.comp_apply,margin]
  ring

#print axioms effective
#print axioms small_error
end Arxiv.«2501.03234».ThetaSuperlogGridBudget
