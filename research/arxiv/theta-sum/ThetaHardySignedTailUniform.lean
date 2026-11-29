import ThetaHardySignedTailSplit
import ThetaHardyBandUniformity

/-! Uniformity across a compact interval of square-root cutoffs, including prime-dependent choices. -/
noncomputable section
open Real Filter Topology Set Finset
namespace Arxiv.«2501.03234».ThetaHardySignedTailUniform
open ThetaHardyCriticalBand ThetaHardyQuarterLabels ThetaHardyPrimeExceptionFilter ThetaHardySignedTailSplit

def negativeBand (p : ℕ) (s : Bool) (a x : ℝ) :=
  -(band p (fun h => signValue s*(S' h p:ℝ)) a (max a x)/((p:ℝ)*log p))
def profile (a x : ℝ) := -(1/(2*π^2)*log (max a x/a))

lemma bands {a b : ℝ} (ha : 0<a) (s : Bool) :
    TendstoUniformlyOn (fun p x => negativeBand p s a x) (profile a) primes (Set.Icc a b) := by
  apply ThetaHardyBandUniformity.uniform _ _ _ ha
  · filter_upwards [odd] with p pr
    intro x y xy
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast pr.1.one_lt.le)))
    apply sum_le_sum
    intro h _
    have order := mul_le_mul_of_nonneg_right (max_le_max_left a xy) (sqrt_nonneg (p:ℝ))
    have pos := mul_nonneg ha.le (sqrt_nonneg (p:ℝ))
    dsimp only
    split_ifs <;> grind
  · intro x _
    have pos : 0< max a x/a := div_pos (ha.trans_le (le_max_left ..)) ha
    exact (continuousAt_const.mul (((continuousAt_const.max continuousAt_id).div_const a).log pos.ne')).neg
  · intro x _
    exact (each_sign ha (le_max_left a x) s).neg

def exceptional (a b ε : ℝ) (p : ℕ) := ∃ t∈Set.Icc a b,ThetaHardySignedTailSplit.exceptional t ε p

theorem original {a b ε : ℝ} (ha : 0<a) (he : 0<ε) : thin (exceptional a b ε) := by
  have d : 0<ε/4 := by positivity
  have r := (bands (b:=b) ha false)
  have s := (bands (b:=b) ha true)
  have good : ∀ᶠ p : ℕ in primes,¬exceptional a b ε p := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp r _ d,Metric.tendstoUniformlyOn_iff.mp s _ d,
      Metric.tendsto_nhds.mp (upper ha) _ d,Metric.tendsto_nhds.mp (lower ha) _ d] with p plus minus h l
    rintro ⟨t,mem,wrong⟩
    specialize plus t mem
    specialize minus t mem
    have e := ThetaHardyBandLocalization.signs p (b:=t) ha.le
    have f := band_decomposition p mem.1
    change ThetaHardyBandLocalization.inside p a t+high p t=high p a at f
    rw [e] at f
    have F := congrArg (fun x : ℝ => x/((p:ℝ)*log p)) f
    simp only [add_div,sub_div] at F
    have G := congrArg (fun x : ℝ => x/((p:ℝ)*log p)) ((partition p t).trans (partition p a).symm)
    simp only [add_div] at G
    rw [Real.dist_eq,abs_lt] at plus minus h l
    simp only [negativeBand,max_eq_right mem.1] at plus minus
    rcases wrong with u|v
    · rw [le_abs] at u
      rcases u with z|z <;> linarith
    · rw [le_abs] at v
      rcases v with z|z <;> linarith
  exact mono (show thin (fun p => ¬¬exceptional a b ε p) from good) (fun _ _ h => not_not_intro h)

end Arxiv.«2501.03234».ThetaHardySignedTailUniform
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailUniform.original
