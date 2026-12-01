import Green59CriticalCutoffCost
import Green59TwoSummandCount

/-! Quantitative density obstruction for pairs of square-logarithmically smooth summands. -/
namespace Green59BinaryDensityThreshold
open Real Filter Finset Green59CriticalCutoffCost Green59TwoSummandCount
open scoped Topology

def ThetaSlope (A : ℝ) : Prop := ∀ K : ℝ, A<K → ∃ C : ℝ, 0 ≤ C ∧
  ∀ n : ℕ, Chebyshev.theta n ≤ K*n+C

theorem normalized {A B R : ℝ} (ap : 0<A) (slope : ThetaSlope A) (bp : 0 ≤ B)
    (room : 2*A*exp B<R) :
    ∀ᶠ y : ℝ in atTop, let s := 1/2-B/log y
      0<s ∧ (∑ p ∈ ⌊y⌋₊.primesLE, -log (1-(p:ℝ)^(-s)))*log y/sqrt y ≤ R := by
  have e : 0<2*exp B := by positivity
  have hA : A<R/(2*exp B) := (lt_div_iff₀ e).mpr (by linarith only [room])
  obtain ⟨K,kA,kR⟩ := exists_between hA
  have kp := ap.trans kA
  have kr : 2*K*exp B<R := by linarith only [(lt_div_iff₀ e).mp kR]
  have rp : 0<R := lt_trans (by positivity) kr
  have hK : 2*K*exp B/R<1 := (div_lt_one rp).mpr kr
  obtain ⟨t,kt,t1⟩ := exists_between hK
  have tp : 0<t := lt_trans (by positivity) kt
  have rt : 2*K*exp B/t<R := (div_lt_iff₀ tp).mpr (by linarith only [(div_lt_iff₀ rp).mp kt])
  obtain ⟨C,cp,hC⟩ := slope K kA
  filter_upwards [eventually_cost kp.le cp hC tp t1 bp (sub_pos.mpr rt)] with y h
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

theorem rate {A B c γ : ℝ} (ap : 0<A) (slope : ThetaSlope A) (bp : 0 ≤ B) (cp : 0<c)
    (gap : γ+2*A*exp B*sqrt c < B) :
    ∀ᶠ N : ℕ in atTop, let y := c*(log N)^2
      ((targets N y).card:ℝ) ≤ (N:ℝ)*exp (-2*γ*log N/log y) := by
  let R := (B-γ)/sqrt c
  have sc := sqrt_pos.mpr cp
  have room : 2*A*exp B<R := (lt_div_iff₀ sc).mpr (by linarith)
  have lN := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have yN : Tendsto (fun N : ℕ => c*(log N)^2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos cp).mpr ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp lN)
  filter_upwards [yN.eventually (normalized ap slope bp room),yN.eventually_gt_atTop 1,
    eventually_ge_atTop 2] with N pair yp hp
  let y := c*(log N)^2
  change 1<y at yp
  have np : 0<N := by omega
  have rx : (0:ℝ)<N := by exact_mod_cast np
  have lp : 0 ≤ log N := log_nonneg (by exact_mod_cast (by omega : 1≤N))
  have sy := sqrt_pos.mpr (lt_trans zero_lt_one yp)
  have ly := log_pos yp
  let L := ∑ p ∈ ⌊y⌋₊.primesLE, -log (1-(p:ℝ)^(-(1/2-B/log y)))
  have h := rankin (zero_le_one.trans yp.le) pair.1 np
  have b : L ≤ R*sqrt y/log y := (le_div_iff₀ ly).mpr ((div_le_iff₀ sy).mp pair.2)
  have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (le_refl ((1/2-B/log y)*log N)) b) (by norm_num : (0:ℝ)≤2))
  have z : sqrt y = sqrt c*log N := by dsimp [y];rw [sqrt_mul cp.le,sqrt_sq lp]
  have id : 2*((1/2-B/log y)*log N+R*sqrt y/log y) = log N + (-2*γ*log N/log y) := by
    rw [z]
    dsimp [R]
    field_simp
    ring
  rw [id,exp_add,exp_log rx] at e
  exact h.trans e

theorem elementary : ThetaSlope (log 4) := by
  intro K h
  refine ⟨0,le_rfl,fun n => ?_⟩
  rw [add_zero]
  exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n))

theorem log_ratio {c : ℝ} (cp : 0<c) :
    Tendsto (fun N : ℕ => log N/log (c*(log N)^2)) atTop atTop := by
  have lN := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have yN : Tendsto (fun N : ℕ => c*(log N)^2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos cp).mpr ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp lN)
  have u : Tendsto (fun x : ℝ => log c/sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have v := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
  have h := (u.add (v.const_mul 2)).comp lN
  rw [mul_zero,add_zero] at h
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.comp lN)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    lN.eventually_gt_atTop 0,yN.eventually_gt_atTop 1] with N sub lp yp
  change 0<log (N:ℝ) at lp
  change 1<c*(log N)^2 at yp
  have sq := sqrt_pos.mpr lp
  change log c/sqrt (log N)+2*(log (log N)/(log N)^(1/2:ℝ))<1 at sub
  rw [← sqrt_eq_rpow] at sub
  have b : log (c*(log N)^2) ≤ sqrt (log N) := by
    rw [log_mul cp.ne' (pow_ne_zero _ lp.ne'),log_pow]
    field_simp at sub
    simpa using sub.le
  apply (le_div_iff₀ (log_pos yp)).mpr
  exact (mul_le_mul_of_nonneg_left b sq.le).trans_eq (mul_self_sqrt lp.le)

theorem density {A c : ℝ} (ap : 0<A) (slope : ThetaSlope A) (cp : 0<c)
    (small : c < 1/(4*(A*exp 1)^2)) :
    Tendsto (fun N : ℕ => ((targets N (c*(log N)^2)).card:ℝ)/N) atTop (𝓝 0) := by
  let z := 2*A*exp 1*sqrt c
  have sq : z^2<1 := by
    have h := (lt_div_iff₀ (show 0<4*(A*exp 1)^2 by positivity)).mp small
    have id : z^2=c*(4*(A*exp 1)^2) := by
      dsimp [z];rw [mul_pow,sq_sqrt cp.le];ring
    rwa [id]
  have z1 : z<1 := by nlinarith [sq_nonneg (z-1)]
  let γ := (1-z)/2
  have gp : 0<γ := by dsimp [γ];linarith
  have work := rate (B:=1) (γ:=γ) ap slope zero_le_one cp
    (show γ+z<1 by dsimp [γ];linarith)
  have decay := tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
    (show -2*γ<0 by linarith)).mpr (log_ratio cp))
  apply squeeze_zero' _ _ decay
  · filter_upwards with N; positivity
  · filter_upwards [work,eventually_gt_atTop 0] with N bound np
    change ((targets N (c*(log N)^2)).card:ℝ)/N ≤ exp (-2*γ*(log N/log (c*(log N)^2)))
    apply (div_le_iff₀ (show 0<(N:ℝ) by exact_mod_cast np)).mpr
    simpa only [mul_div_assoc,mul_comm (N:ℝ)] using bound

#print axioms Green59BinaryDensityThreshold.log_ratio
#print axioms Green59BinaryDensityThreshold.density

#print axioms Green59BinaryDensityThreshold.ThetaSlope
#print axioms Green59BinaryDensityThreshold.normalized
#print axioms Green59BinaryDensityThreshold.rate
#print axioms Green59BinaryDensityThreshold.elementary
end Green59BinaryDensityThreshold
