import ThetaHardyLogHeightAbel

/-! A uniform bound for differentiable tests from the signed tail discrepancy. -/
noncomputable section
open Real Finset Set Filter MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLogTestBound
open ThetaHardyLogHeightAbel (tail)

lemma baseline {f g : ℝ → ℝ} (hg : Continuous g) (D : ∀ t,HasDerivAt f (g t) t) :
    (∫ t in (1/2:ℝ)..1,f t)/2 = f (1/2)/4+(∫ t in (1/2:ℝ)..1,((1-t)/2)*g t) := by
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (D t).continuousAt
  have slope (t : ℝ) : HasDerivAt (fun x : ℝ => (1-x)/2) (-1/2) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).div_const 2
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(1/2:ℝ)) (b:=1) (u:=fun x : ℝ => (1-x)/2) (u':=fun _ : ℝ => -1/2) (v:=f) (v':=g)
    (by fun_prop) cont.continuousOn (fun t _ => slope t) (fun t _ => D t)
    (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  linarith only [h]

theorem original {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (inrange : ∀ i∈s,x i∈Set.Ioc (1/2) 1)
    {δ K : ℝ} (bounds : ∀ t∈Set.Icc (1/2:ℝ) 1,|tail s x w t-(1-t)/2|≤δ)
    {f g : ℝ → ℝ} (hg : Continuous g) (D : ∀ t,HasDerivAt f (g t) t)
    (bounded : ∀ t∈Set.Icc (1/2:ℝ) 1,|g t|≤K) :
    |(∑ i∈s,w i*f (x i))-(∫ t in (1/2:ℝ)..1,f t)/2|≤δ*(|f (1/2)|+K/2) := by
  have mass := bounds (1/2) ⟨le_rfl,by norm_num⟩
  have left : tail s x w (1/2)=∑ i∈s,w i := by
    unfold tail
    exact sum_congr rfl fun i hi => if_pos (inrange i hi).1
  rw [left,show (1-(1/2:ℝ))/2=1/4 by norm_num] at mass
  have E := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1/2:ℝ)) (b:=1)
    (f:=fun t => tail s x w t*g t-((1-t)/2)*g t) (C:=δ*K) (by
      intro t ht
      have mem : t∈Set.Icc (1/2:ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ)≤1)] at ht
        exact ⟨ht.1.le,ht.2⟩
      rw [Real.norm_eq_abs,←sub_mul,abs_mul]
      exact mul_le_mul (bounds t mem) (bounded t mem) (abs_nonneg _) ((abs_nonneg _).trans (bounds t mem)))
  rw [intervalIntegral.integral_sub (ThetaHardyLogHeightAbel.tail_int s x w hg)
    ((by fun_prop : Continuous (fun t : ℝ => ((1-t)/2)*g t)).intervalIntegrable _ _),Real.norm_eq_abs] at E
  rw [ThetaHardyLogHeightAbel.identity s x w (fun i hi => ⟨(inrange i hi).1.le,(inrange i hi).2⟩) hg D,
      baseline hg D]
  have A := abs_add_le (f (1/2)*((∑ i∈s,w i)-1/4))
    ((∫ t in (1/2:ℝ)..1,tail s x w t*g t)-(∫ t in (1/2:ℝ)..1,((1-t)/2)*g t))
  rw [abs_mul] at A
  have M := mul_le_mul_of_nonneg_left mass (abs_nonneg (f (1/2)))
  rw [show |1-(1/2:ℝ)|=1/2 by norm_num] at E
  convert A.trans (add_le_add M E) using 1 <;> congr 1 <;> ring

end Arxiv.«2501.03234».ThetaHardyLogTestBound
#print axioms Arxiv.«2501.03234».ThetaHardyLogTestBound.original
