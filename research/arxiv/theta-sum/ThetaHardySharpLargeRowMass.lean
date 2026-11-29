import ThetaHardyRegularLabelWeight
import ThetaHardyParetoTails

/-! The sharp sign shares for absolute mass occur along primes one modulo eight. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySharpLargeRowMass
open ThetaHyperbolaDilation ThetaHardySignedTailMass ThetaHardyLargeRowMass
open ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff ThetaHardyTotalLabelWeight

theorem original (neg : Bool) : ∃ p : ℕ → ℕ, (∀ i,(p i).Prime ∧ p i%8=1) ∧
    Tendsto (fun i => ((i+2:ℕ):ℝ)/(p i).sqrt) atTop (𝓝 0) ∧
    Tendsto (fun i => share (p i) (i+2) neg) atTop (𝓝 (3/4)) ∧
    Tendsto (fun i => share (p i) (i+2) (!neg)) atTop (𝓝 (1/4)) := by
  choose p hp hc hg eL eH reg using fun i : ℕ => ThetaHardyQuarterPrimeExamples.in_regular_class (i+1) (by omega) neg
  let H (i : ℕ) := i+2
  let L (i : ℕ) := i+1
  have hH : Tendsto H atTop atTop := tendsto_atTop_mono (fun i => by dsimp [H];omega : ∀ i : ℕ,i≤H i) tendsto_id
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun i => by dsimp [L];omega : ∀ i : ℕ,i≤L i) tendsto_id
  have B := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hH
  have hsmall : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => by positivity) _ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop B)
    intro i
    have P : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (hp i).pos)
    have h : (H i:ℝ)^2≤(p i).sqrt := by exact_mod_cast hg i
    rw [div_le_div_iff₀ P (by dsimp [H,Function.comp_apply];positivity)]
    change (H i:ℝ)*H i≤1*(p i).sqrt
    nlinarith only [h]
  have pr : ∀ᶠ i in atTop,(p i).Prime ∧ p i%2=1 := Eventually.of_forall fun i => ⟨hp i,by have := hc i;omega⟩
  have R : Tendsto (fun i => (L i:ℝ)/H i) atTop (𝓝 1) := by
    have r := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop B)
    rw [sub_zero] at r
    apply r.congr
    intro i
    simp only [Function.comp_apply,H,L,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring
  have lower (ε : ℝ) (he : 0<ε) : ∀ᶠ i in atTop, 3/4-ε< share (p i) (H i) neg := by
    apply ThetaHardyWeightedShareTransfer.lower pr hH hsmall R 3 neg _ he
    apply Eventually.of_forall
    intro i
    let : Fact (p i).Prime := ⟨hp i⟩
    have op : p i%2=1 := by have := hc i;omega
    have sm := hg i
    have hs : (i+2)^2*((i+2)^2)≤p i := (Nat.mul_self_le_mul_self sm).trans (Nat.sqrt_le (p i))
    have cap : 2*(i+1)^2<p i := by
      have ha : 2≤(i+2)^2 := by nlinarith only [Nat.zero_le i,sq_nonneg (i:ℤ)]
      have hb : (i+1)^2<(i+2)^2 := by nlinarith only [Nat.zero_le i]
      exact (Nat.mul_lt_mul_of_pos_left hb (by decide : 0<2)).trans_le ((Nat.mul_le_mul_right _ ha).trans hs)
    exact ⟨by dsimp [L,H];omega,(eL i).2.1,cap,ThetaHardyQuarterPrimeExamples.inner_gap (by omega) (eH i),
      ThetaHardyRegularLabelWeight.abundant_weight op (eL i) neg (reg i)⟩
  have lim : Tendsto (fun i => share (p i) (H i) neg) atTop (𝓝 (3/4)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [lower ε he,ThetaHardyWeightedQuarterTails.original pr hH hsmall he] with i lo up
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [lo,(up neg).2]
  refine ⟨p,fun i => ⟨hp i,hc i⟩,hsmall,lim,?_⟩
  have T := ThetaHardyAbsoluteTailMass.original pr hH hsmall
  have Z := T.eventually (lt_mem_nhds (by positivity : (0:ℝ)<1/π^2))
  have tail := (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  norm_num at tail
  apply tail.congr'
  filter_upwards [Z] with i z
  have pos := (div_pos_iff_of_pos_right (pow_pos (ThetaHardyTotalLabelWeight.log_pos (show 0<H i by dsimp [H];omega)) 2)).mp z
  change 1-share (p i) (H i) neg=share (p i) (H i) (!neg)
  apply sub_eq_iff_eq_add.mpr
  unfold share
  rw [←add_div,add_comm,both _ (by positivity),div_self pos.ne']

#print axioms original
end Arxiv.«2501.03234».ThetaHardySharpLargeRowMass
