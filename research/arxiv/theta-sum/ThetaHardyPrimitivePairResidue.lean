import ThetaHardyPrimitivePairMass
import ThetaHardyDiagonalContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! The primitive odd pair mass has normalized residue two over pi squared. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimitivePairResidue
open ThetaHardyPrimitivePairMass ThetaHardyPowerReflection ThetaHardyDiagonalContinuation

lemma diagonal_two : diagonal 2=(Real.pi:ℂ)^2/8 := by
  rw [product (by norm_num : (2:ℂ)≠1),riemannZeta_two]
  norm_num [Complex.cpow_neg]
  ring

theorem squared_center :
    Tendsto (fun d : ℝ => center (1+2*d)) (𝓝[>] 0) (𝓝 (π^2/8)) := by
  have h : ContinuousAt diagonal (2:ℂ) :=
    (DirichletCharacter.differentiableAt_LFunction (1:DirichletCharacter ℂ 2) _ (Or.inl (by norm_num))).continuousAt
  have arg : Tendsto (fun d : ℝ => 1+((1+2*d:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (2:ℂ)) := by
    have g : Continuous (fun d : ℝ => 1+((1+2*d:ℝ):ℂ)) := by fun_prop
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_ofNat,mul_zero,add_zero,one_add_one_eq_two] using (g.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have H := Complex.continuous_re.continuousAt.tendsto.comp (h.tendsto.comp arg)
  rw [diagonal_two] at H
  have V : ((π:ℂ)^2/8).re=π^2/8 := by
    have he : (↑(π^2/8:ℝ):ℂ)=(π:ℂ)^2/8 := by push_cast;rfl
    rw [← he,Complex.ofReal_re]
  rw [← V]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0<d at hd
  change (diagonal (1+((1+2*d:ℝ):ℂ))).re=_
  rw [positive_degree (by positivity : 0<1+2*d),Complex.ofReal_re]

theorem residue : Tendsto (fun d : ℝ => d^2*mass d) (𝓝[>] 0) (𝓝 (2/π^2)) := by
  have h := (ThetaHardyPowerCenter.residue.pow 2).div squared_center (by positivity)
  have k : (1/2:ℝ)^2/(π^2/8)=2/π^2 := by ring
  rw [← k]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0<d at hd
  have hC := (ThetaHardyPowerCenter.bounds (by positivity : 0<1+2*d)).1
  have pos : 0<center (1+2*d) := lt_of_lt_of_le (by positivity) hC
  change (d*center d)^2/center (1+2*d)=d^2*mass d
  rw [mul_pow,content_formula hd]
  rw [div_eq_iff pos.ne']
  ring

#print axioms squared_center
#print axioms residue
end Arxiv.«2501.03234».ThetaHardyPrimitivePairResidue
