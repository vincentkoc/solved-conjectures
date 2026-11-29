import ThetaHardyQuarterPrimeExamples

/-! The fractions one quarter and three quarters are attained even with all primes one modulo eight. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySharpQuarterTails
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHyperbolaDilation
open ThetaHardySignedTailCounts ThetaHardyQuarterTails
open ThetaOddHyperbolaCount (scale)

theorem original (neg : Bool) : ∃ p : ℕ → ℕ, (∀ i,(p i).Prime ∧ p i%8=1) ∧
    Tendsto (fun i => ((i+2:ℕ):ℝ)/(p i).sqrt) atTop (𝓝 0) ∧
    Tendsto (fun i => fraction (p i) (i+2) neg) atTop (𝓝 (3/4)) ∧
    Tendsto (fun i => fraction (p i) (i+2) (!neg)) atTop (𝓝 (1/4)) := by
  choose p hp hc hg hw using fun i : ℕ => ThetaHardyQuarterPrimeExamples.prime (i+1) (by omega) neg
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
  let N (i : ℕ) : ℝ := (above (p i) ((p i:ℝ)/H i)).card
  have Nlim : Tendsto (fun i => N i/scale (H i)) atTop (𝓝 (2/π^2)) := ThetaHardyMesoscopicCounts.original pr hH hsmall
  have nz := Nlim.eventually (lt_mem_nhds (by positivity : (0:ℝ)<2/π^2))
  have pos (i : ℕ) := scale_pos (show 0<H i by dsimp [H];omega)
  have R : Tendsto (fun i => (L i:ℝ)/H i) atTop (𝓝 1) := by
    have r := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop B)
    rw [sub_zero] at r
    apply r.congr
    intro i
    simp only [Function.comp_apply,H,L,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring
  have C := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp hL).mul ((dilation (by norm_num : (0:ℝ)<1) hH R).2)
  rw [mul_one] at C
  have P : Tendsto (fun i => ((labels (L i)).card:ℝ)/scale (H i)) atTop (𝓝 (2/π^2)) := by
    apply C.congr
    intro i
    dsimp only [Function.comp_apply]
    field_simp [(scale_pos (show 0<L i by dsimp [L];omega)).ne']
  have Z : Tendsto (fun i => 10*(L i:ℝ)/scale (H i)) atTop (𝓝 0) := by
    apply ((R.const_mul 10).div_atTop (log_top.comp hH)).congr
    intro i
    simp only [scale,Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
    ring
  have G : Tendsto (fun i => scale (H i)) atTop atTop := by
    exact B.atTop_mul_atTop₀ (log_top.comp hH)
  have lower := ((((P.const_mul 3).sub Z).sub ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop G)).div Nlim (by positivity)).div_const 4
  have lv : (3*(2/π^2)-0-0)/(2/π^2)/4=3/4 := by field_simp [Real.pi_ne_zero];ring
  rw [lv] at lower
  have ll : Tendsto (fun i => fraction (p i) (H i) neg) atTop (𝓝 (3/4)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have A := lower.eventually (lt_mem_nhds (show (3:ℝ)/4-ε<3/4 by linarith))
    filter_upwards [ThetaHardyQuarterTails.original pr hH hsmall he,A,nz] with i upper m zn
    have nn := (div_pos_iff_of_pos_right (pos i)).mp zn
    have bot : 3/4-ε<fraction (p i) (H i) neg := by
      change 3/4-ε<(3*(((labels (L i)).card:ℝ)/scale (H i))-10*L i/scale (H i)-2/scale (H i))/(N i/scale (H i))/4 at m
      rw [←mul_div_assoc,←sub_div,←sub_div,div_div_div_cancel_right₀ (pos i).ne',
        lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ nn] at m
      unfold fraction
      change 3/4-ε < _/N i
      rw [lt_div_iff₀ nn]
      have t := hw i
      change 3*((labels (L i)).card:ℝ)-10*L i-2≤4*(aboveSign (p i) ((p i:ℝ)/H i) neg).card at t
      linarith only [m,t]
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [bot,(upper neg).2]
  refine ⟨p,fun i => ⟨hp i,hc i⟩,hsmall,ll,?_⟩
  have tail := (tendsto_const_nhds (x:=(1:ℝ))).sub ll
  norm_num at tail
  apply tail.congr'
  filter_upwards [nz] with i z
  have nn := (div_pos_iff_of_pos_right (pos i)).mp z
  change 1-fraction (p i) (H i) neg=fraction (p i) (H i) (!neg)
  apply sub_eq_iff_eq_add.mpr
  unfold fraction
  rw [←add_div,add_comm,←Nat.cast_add,ThetaHardySignedTailCounts.split _ (by positivity),div_self nn.ne']

#print axioms original
end Arxiv.«2501.03234».ThetaHardySharpQuarterTails
