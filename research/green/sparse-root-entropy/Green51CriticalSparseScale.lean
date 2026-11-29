import Green51SparseLogSandwich
import Green51SparseRootEntropyLaw

/-! # Logarithmic size parameters at the one-direction critical window -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Real Filter
open scoped Topology

theorem central_log_ratio {a b : ℕ→ℝ} {t : ℝ} (bg : Tendsto b atTop atTop)
    (center : Tendsto (fun n => a n-b n) atTop (𝓝 t)) :
    Tendsto a atTop atTop ∧ Tendsto (fun n => Real.log (a n)/b n) atTop (𝓝 0) := by
  have ag : Tendsto a atTop atTop := by simpa using center.add_atTop bg
  have norm : Tendsto (fun n => a n/b n) atTop (𝓝 1) := by
    have h := (center.div_atTop bg).add_const 1
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [bg.eventually_gt_atTop 0] with n p
    change (a n-b n)/b n+1=a n/b n
    field_simp <;> ring
  have ratio := norm.log (by norm_num : (1:ℝ)≠0)
  simp only [Real.log_one] at ratio
  have slow : Tendsto (fun n => Real.log (b n)/b n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp bg
  refine ⟨ag,?_⟩
  have h := (ratio.div_atTop bg).add slow
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [ag.eventually_gt_atTop 0,bg.eventually_gt_atTop 0] with n pa pb
  change Real.log (a n/b n)/b n+Real.log (b n)/b n=_
  rw [Real.log_div pa.ne' pb.ne']; ring

theorem critical_sparse_scale (d : ℕ→ℕ) {t : ℝ}
    (center : Tendsto (fun n => (d n:ℝ)^2/(2^n:ℕ)-Real.log (8*(2^n:ℕ):ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop ∧
    Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop ∧
    Tendsto (fun n => sliceLog n (d n)/Real.log (8*(2^n:ℕ):ℝ)) atTop (𝓝 (1/2)) := by
  let m (n : ℕ) : ℝ := (2^n:ℕ)
  let b (n : ℕ) : ℝ := Real.log (8*m n)
  let a (n : ℕ) : ℝ := (d n:ℝ)^2/m n
  have mg : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have mp (n : ℕ) : 0< m n := by dsimp [m]; positivity
  have hg : Tendsto (fun n => 8*m n) atTop atTop := mg.const_mul_atTop (by norm_num)
  have bg : Tendsto b atTop atTop := Real.tendsto_log_atTop.comp hg
  have cc : Tendsto (fun n => a n-b n) atTop (𝓝 t) := center
  obtain ⟨ag,raz⟩ := central_log_ratio bg cc
  have pp : ∀ᶠ n in atTop, 0<(d n:ℝ) := by
    filter_upwards [ag.eventually_gt_atTop 0] with n h
    by_contra! z
    have zd : (d n:ℝ)=0 := by linarith [Nat.cast_nonneg (d n) (α:=ℝ)]
    simp [a,zd] at h
  have first : Tendsto (fun n => (d n:ℝ)/Real.sqrt (m n)) atTop atTop := by
    apply (Real.tendsto_sqrt_atTop.comp ag).congr
    intro n
    change Real.sqrt ((d n:ℝ)^2/m n)=_
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (Nat.cast_nonneg _)]
  have correction : Tendsto (fun n => Real.log 8/b n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop bg
  have ratio : Tendsto (fun n => sliceLog n (d n)/b n) atTop (𝓝 (1/2)) := by
    have h := ((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub correction).sub raz
    have hi := h.div_const 2
    norm_num at hi
    apply hi.congr'
    filter_upwards [pp,bg.eventually_gt_atTop 0] with n p pb
    have id : 2*sliceLog n (d n)=b n-Real.log 8-Real.log (a n) := by
      dsimp [sliceLog,b,a]
      change 2*Real.log (m n/(d n:ℝ))=Real.log (8*m n)-Real.log 8-Real.log ((d n:ℝ)^2/m n)
      rw [Real.log_mul (by norm_num) (mp n).ne',Real.log_div (mp n).ne' p.ne',
        Real.log_div (by positivity) (mp n).ne',Real.log_pow]
      ring
    change (1-Real.log 8/b n-Real.log (a n)/b n)/2=sliceLog n (d n)/b n
    field_simp
    linarith
  have lg : Tendsto (fun n => sliceLog n (d n)) atTop atTop := by
    have h := ratio.pos_mul_atTop (by norm_num : (0:ℝ)<1/2) bg
    apply h.congr'
    filter_upwards [bg.eventually_gt_atTop 0] with n pb
    exact div_mul_cancel₀ _ pb.ne'
  refine ⟨first,?_,ratio⟩
  apply (Real.tendsto_exp_atTop.comp lg).congr'
  filter_upwards [pp] with n p using Real.exp_log (div_pos (mp n) p)

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.central_log_ratio
#print axioms Green51SparseRootEntropy.critical_sparse_scale
