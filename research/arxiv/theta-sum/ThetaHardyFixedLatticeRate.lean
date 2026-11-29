import ThetaHardyLatticeTail

/-! Every fixed lattice of positive signed Hardy degrees recovers the residual in Haar mean square. -/
noncomputable section
open Filter Topology Finset Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyFixedLatticeRate
open ThetaHardyEndpointPowerSaving ThetaHardyBinomialWeights ThetaHardyLatticeTail ThetaHardyBinomialCutoffs
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators ThetaHardyEndpointBlocks

lemma half_scale {k : ℕ} (hk : 2≤k) {b : ℝ} (hb : 0≤b) :
    (↑(k/2):ℝ)^(-b)≤(3:ℝ)^b*(k:ℝ)^(-b) := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have n : (k:ℝ)/3≤(↑(k/2):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast (by omega : k≤k/2*3)
  apply (rpow_le_rpow_of_nonpos (div_pos kp (by norm_num)) n (neg_nonpos.mpr hb)).trans_eq
  rw [div_rpow kp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ)≤3),div_inv_eq_mul,mul_comm]

theorem rate {d : ℝ} (hd : 0<d) : ∃ C : ℝ,0<C ∧ ∀ k : ℕ,2≤k →
    ‖predictor k hd-endpoint‖≤C*(k:ℝ)^(-(saving/d)) := by
  obtain ⟨D,hD,H⟩ := power_saving
  let B := 2*D*constant saving d
  have bp : 0<B := mul_pos (by positivity) (constant_pos saving_pos hd)
  let b := saving/d
  have pb : 0<b := div_pos saving_pos hd
  refine ⟨B*3^b,mul_pos bp (rpow_pos_of_pos (by norm_num) b),?_⟩
  intro k hk
  let m := k/2
  let t := k-m
  have hm : 0 < m := by dsimp [m];omega
  have ht : m≤t := by dsimp [m,t];omega
  have eq : m+t=k := by dsimp [m,t];omega
  have boundN (N : ℕ) (hN : 1≤N) :
      ‖sections k d N-endpoint‖≤‖cutoff N-endpoint‖+B*(m:ℝ)^(-b) := by
    rw [summation (by omega : 0<k) d hN]
    apply (norm_add_le ..).trans
    apply add_le_add
    · rw [norm_smul,Real.norm_of_nonneg (bounded hd.le hN k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (bounded hd.le hN k).2
    · simpa only [eq] using ThetaHardyLatticeTail.finite saving_pos hd hD.le H hm ht hN
  have L := ((converges k hd).sub_const endpoint).norm
  have R := ((ThetaHardyHyperbolicEndpoint.limit.sub_const endpoint).norm).add_const (B*(m:ℝ)^(-b))
  have le := le_of_tendsto_of_tendsto L R ((eventually_ge_atTop 1).mono fun N hN => boundN N hN)
  simp only [sub_self,norm_zero,zero_add] at le
  exact le.trans ((mul_le_mul_of_nonneg_left (half_scale hk pb.le) bp.le).trans_eq (by ring))

theorem convergence {d : ℝ} (hd : 0<d) : Tendsto (fun k => predictor k hd) atTop (𝓝 endpoint) := by
  obtain ⟨C,_,bound⟩ := rate hd
  have H := ((tendsto_rpow_neg_atTop (div_pos saving_pos hd)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 2).mono fun k hk => bound k hk) (by simpa using H)

#print axioms rate
#print axioms convergence
end Arxiv.«2501.03234».ThetaHardyFixedLatticeRate
