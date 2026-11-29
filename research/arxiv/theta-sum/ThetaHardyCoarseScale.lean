import ThetaHardyHeightScale
import ThetaHardyCoarseMass

/-! A constant multiple of the integer square root suffices for the absolute-mass upper bound. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyCoarseScale
open ThetaHardyExtremeCutoff ThetaHardyTotalLabelWeight ThetaHardyHeightScale
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

theorem scales {ι : Type*} {l : Filter ι} {p : ι → ℕ} (P : Tendsto p l atTop) (b : ℕ) (hb : 0<b) :
    let B := fun i => b*(p i).sqrt
    Tendsto (fun i => (cost (p i):ℝ)/root (p i)+root (p i)/(B i+1:ℕ)) l (𝓝 (4+1/b)) ∧
    Tendsto (fun i => (B i:ℝ)/p i) l (𝓝 0) ∧
    Tendsto (fun i => W (B i)/(log (p i:ℝ))^2) l (𝓝 (1/(4*π^2))) ∧
    Tendsto (fun i => ((labels (B i)).card:ℝ)*((4*(B i)+2:ℝ)/p i)/(log (p i:ℝ))^2) l (𝓝 0) := by
  intro B
  have A := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp P
  have R : Tendsto (fun i => root (p i)) l atTop := tendsto_sqrt_atTop.comp A
  have nl := Real.tendsto_log_atTop.comp A
  have rt : Tendsto (fun i => ((p i).sqrt:ℝ)/root (p i)) l (𝓝 1) := by
    simpa only [root,Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp R
  have bp : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have br : Tendsto (fun i => (B i:ℝ)/root (p i)) l (𝓝 (b:ℝ)) := by
    simpa only [B,Nat.cast_mul,mul_one,←mul_div_assoc] using rt.const_mul (b:ℝ)
  have G : Tendsto B l atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (br.pos_mul_atTop bp R).congr'
    filter_upwards [R.eventually_gt_atTop 0] with i ri
    exact div_mul_cancel₀ _ ri.ne'
  have zz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop R
  have add := br.add zz
  rw [add_zero] at add
  have inv := add.inv₀ bp.ne'
  have z := ((rt.const_mul 4).add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop R)).add inv
  simp only [mul_one,add_zero] at z
  rw [←one_div (b:ℝ)] at z
  refine ⟨z.congr ?_,(br.div_atTop R).congr ?_,?_⟩
  · intro i
    change 4*(((p i).sqrt:ℝ)/root (p i))+2/root (p i)+((B i:ℝ)/root (p i)+1/root (p i))⁻¹=_
    unfold cost
    push_cast
    rw [←add_div,inv_div,←mul_div_assoc,←add_div]
  · intro i
    change (B i:ℝ)/root (p i)/root (p i)=_
    rw [div_div,root,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have S := scale_ratio P G bp br
  have lg := S.div br bp.ne'
  have eq : ((b:ℝ)/2)/b=1/2 := by field_simp
  rw [eq] at lg
  have L : Tendsto (fun i => logScale (B i)/log (p i:ℝ)) l (𝓝 (1/2)) := by
    apply lg.congr'
    filter_upwards [R.eventually_gt_atTop 0,G.eventually_gt_atTop 0] with i ri bi
    change (scale (B i)/(root (p i)*log (p i:ℝ)))/((B i:ℝ)/root (p i))=_
    unfold scale logScale
    field_simp [ri.ne',Nat.cast_ne_zero.mpr bi.ne']
  have w := (ThetaHardyTotalLabelWeight.original.comp G).mul (L.pow 2)
  have v : (1/π^2)*(1/2:ℝ)^2=1/(4*π^2) := by ring
  rw [v] at w
  refine ⟨w.congr' ?_,?_⟩
  · filter_upwards [G.eventually_gt_atTop 0] with i bi
    change W (B i)/logScale (B i)^2*(logScale (B i)/log (p i:ℝ))^2=_
    rw [div_pow,←mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (ThetaHardyTotalLabelWeight.log_pos bi).ne')]
  · have m := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G).mul S
    have f := (br.const_mul 4).add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop R)
    have j := (m.mul f).div_atTop nl
    apply j.congr'
    filter_upwards [G.eventually_gt_atTop 0,P.eventually_gt_atTop 1] with i bi pi
    change (((labels (B i)).card:ℝ)/scale (B i)*(scale (B i)/(root (p i)*log (p i:ℝ))))*
      (4*((B i:ℝ)/root (p i))+2/root (p i))/log (p i:ℝ)=_
    rw [div_mul_div_cancel₀ (ThetaHyperbolaDilation.scale_pos bi).ne',←mul_div_assoc,←add_div,div_mul_div_comm]
    have non : 0<root (p i) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0<p i))
    have sq : root (p i)*root (p i)=(p i:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    field_simp [non.ne',(Real.log_pos (show (1:ℝ)<p i by exact_mod_cast pi)).ne',Nat.cast_ne_zero.mpr (show p i≠0 by omega)]
    nlinarith only [sq]

#print axioms scales
end Arxiv.«2501.03234».ThetaHardyCoarseScale
