import ThetaHardyBinomialCutoffs

/-! A summable polynomial-geometric majorant controls every extrapolation order. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyBinomialRate
open ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaHardyBinomialCutoffs
open ThetaHardyEndpointBlocks ThetaHardyEndpointWeights ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators

def mass (k i : ℕ) := ((i:ℝ)+1)^k*(1/2:ℝ)^i

lemma summable_mass (k : ℕ) : Summable (mass k) := by
  have H := summable_pow_mul_geometric_of_norm_lt_one k (r:=(1/2:ℝ)) (by norm_num)
  have T := (summable_nat_add_iff 1).mpr H
  apply (T.mul_left 2).congr
  intro i
  simp only [mass,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

lemma total {D d : ℝ} (hD : 0≤D) (hd : 0≤d)
    (h : ∀ i n : ℕ,level i≤n → ‖cutoff n-endpoint‖≤D*(1/2:ℝ)^i) (k j : ℕ) :
    ‖tails k d 1 (level j)‖≤(D*(d*log radix)^k)*(∑ i∈range j,mass k i) := by
  induction j with
  | zero => simp [level,tails]
  | succ j ih =>
    rw [show tails k d 1 (level (j+1))=tails k d 1 (level j)+tails k d (level j) (level (j+1)) from
      (sum_Ico_consecutive _ (level_pos j) (level_mono j)).symm,sum_range_succ,mul_add]
    exact (norm_add_le ..).trans (add_le_add ih (ThetaHardyBinomialBlocks.bound hD hd h k j))

theorem rate {k : ℕ} (hk : 0<k) : ∃ C : ℝ,0<C ∧ ∀ (d : ℝ) (hd : 0<d),‖predictor k hd-endpoint‖≤C*d^k := by
  obtain ⟨D,hD,H⟩ := geometric
  have mNN (i : ℕ) : 0 ≤ mass k i := by unfold mass;positivity
  have m : 0≤∑' i,mass k i := tsum_nonneg mNN
  have log_pos' := Real.log_pos (by exact_mod_cast radix_big : 1<(radix:ℝ))
  let C := D*(log radix)^k*(1+∑' i,mass k i)
  have cp : 0<C := by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  intro d hd
  have boundN (j : ℕ) : ‖sections k d (level j)-endpoint‖≤D*(1/2:ℝ)^j+C*d^k := by
    rw [summation hk d (level_pos j)]
    apply (norm_add_le ..).trans
    apply add_le_add
    · rw [norm_smul,Real.norm_of_nonneg (bounded hd.le (level_pos j) k).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bounded hd.le (level_pos j) k).2).trans (H j _ le_rfl)
    · apply (total hD.le hd.le H k j).trans
      have v := (summable_mass k).sum_le_tsum (range j) (fun i _ => mNN i)
      have hmul := mul_le_mul_of_nonneg_left (v.trans (le_add_of_nonneg_left zero_le_one)) (show 0≤D*(d*log radix)^k by positivity)
      exact hmul.trans_eq (by unfold C;rw [mul_pow];ring)
  have left := (((converges k hd).comp level_top).sub_const endpoint).norm
  have right := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).const_mul D).add_const (C*d^k)
  exact le_of_tendsto_of_tendsto' left (by simpa using right) boundN

#print axioms rate
end Arxiv.«2501.03234».ThetaHardyBinomialRate
