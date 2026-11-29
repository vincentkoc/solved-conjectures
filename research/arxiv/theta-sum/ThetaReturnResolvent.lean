import ThetaInducedReturnWeights

/-! A finite renewal envelope obtained by summing the neutral preimages. -/
noncomputable section
open Set Finset Real
namespace Arxiv.«2501.03234».ThetaReturnResolvent
open ThetaInducedReturnWeights ThetaInducedPrefixDensity ThetaNeutralReturnRun ThetaPrefixCellIntegral

def shell (a : ℝ) (s : ℕ) (x : ℝ) := (jac s x*rho (point s x))^a
def envelope (a z : ℝ) (t : ℕ) (x : ℝ) := ∑ s ∈ range (t+1), z^s*shell a s x

lemma shell_bounds {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) (s : ℕ) :
    0 ≤ shell a s x ∧ shell a s x ≤ 1 := by
  have hr := rho_bounds (point_mem s hx)
  have hj : jac s x ≤ 1 := by
    have h1 := den_ge (s := s) hx.2
    have h := (inv_le_one₀ (zero_lt_one.trans_le h1)).mpr h1
    simpa only [jac,one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans h1)) h 2
  have hn : 0 ≤ jac s x*rho (point s x) := mul_nonneg (sq_nonneg _) (by linarith only [hr.1])
  exact ⟨rpow_nonneg hn _,(rpow_le_rpow hn (by simpa only [one_mul] using mul_le_mul hj hr.2 (by linarith only [hr.1] : 0 ≤ rho (point s x)) zero_le_one : jac s x*rho (point s x) ≤ 1) ha).trans_eq (one_rpow _)⟩

lemma back_point (s : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    point s (inc 0 x) = point (s+1) x := by
  induction s with
  | zero => rw [next 0 hx.2]; simp [point,den]
  | succ s ih => rw [next s (inc_mem 0 hx).2,ih,next (s+1) hx.2]

lemma back_jac (s : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (inc 0 x)^2*jac s (inc 0 x) = jac (s+1) x := by
  induction s with
  | zero => rw [jac_next 0 hx.2]; simp [jac,point,den]
  | succ s ih => rw [jac_next s (inc_mem 0 hx).2,← mul_assoc,ih,back_point s hx,jac_next (s+1) hx.2]

theorem neutral_step {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a z : ℝ) (t : ℕ) :
    z*((inc 0 x)^2)^a*envelope a z t (inc 0 x) = envelope a z (t+1) x-(rho x)^a := by
  have hn (s : ℕ) : ((inc 0 x)^2)^a*shell a s (inc 0 x) = shell a (s+1) x := by
    unfold shell
    have hρ : 0 ≤ rho (point s (inc 0 x)) := by linarith only [(rho_bounds (point_mem s (inc_mem 0 hx))).1]
    rw [← mul_rpow (sq_nonneg (inc 0 x)) (mul_nonneg (show 0 ≤ jac s (inc 0 x) from sq_nonneg _) hρ),← mul_assoc,back_jac s hx,back_point s hx]
  unfold envelope
  rw [mul_sum,sum_range_succ' (fun s => z^s*shell a s x) (t+1)]
  simp only [pow_zero,one_mul,show shell a 0 x = (rho x)^a by simp [shell,jac,point,den],add_sub_cancel_right]
  apply sum_congr rfl
  intro s _
  rw [pow_succ,← hn]
  ring

theorem return_step {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a : ℝ) (s i : ℕ) (b : Bool) :
    ((digit i b x)^2)^a * shell a s (digit i b x) = (rho x)^a*(prob s i b x)^a := by
  have hr : 0 < rho x := (show (0 : ℝ)<1/2 by norm_num).trans_le (rho_bounds hx).1
  have hu : 0 ≤ rho (target s i b x) := by linarith only [(rho_bounds (target_mem s i b hx)).1]
  unfold shell
  rw [← mul_rpow (sq_nonneg (digit i b x)) (mul_nonneg (show 0 ≤ jac s (digit i b x) from sq_nonneg _) (show 0 ≤ rho (point s (digit i b x)) from hu)),← mul_rpow hr.le (prob_pos s i b hx).le]
  congr 1
  unfold prob derivative target
  field_simp

theorem bounded {a z x : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hz' : z < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (t : ℕ) : envelope a z t x ≤ (1-z)⁻¹ := by
  have h := (hasSum_geometric_of_lt_one hz hz')
  apply (sum_le_sum (s := range (t+1)) (fun s _ =>
    mul_le_mul_of_nonneg_left (shell_bounds ha hx s).2 (pow_nonneg hz s))).trans
  simp only [mul_one]
  exact (h.summable.sum_le_tsum _ (fun s _ => pow_nonneg hz s)).trans_eq h.tsum_eq

#print axioms neutral_step
#print axioms return_step
#print axioms bounded
end Arxiv.«2501.03234».ThetaReturnResolvent
