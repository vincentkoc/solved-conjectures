import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Characteristic function of a centered and scaled binomial count -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Finset Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ProbabilityTheory Topology

theorem binomial_exponential (m : ℕ) (p : Set.Icc (0:ℝ) 1) (z : ℂ) :
    (∫ x : ℝ,cexp ((x:ℂ)*z) ∂Bin(ℝ,m,p))=(1+((p:ℝ):ℂ)*(cexp z-1))^m := by
  have id : ((p:ℝ):ℂ)*cexp z+((1-(p:ℝ):ℝ):ℂ)=1+((p:ℝ):ℂ)*(cexp z-1) := by
    push_cast;ring
  rw [integral_map_cast_binomial,← id,add_pow,← Nat.range_succ_eq_Iic]
  apply sum_congr rfl
  intro i _
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.exp_nat_mul,mul_pow]
  ring

noncomputable def normalized (m : ℕ) (p : Set.Icc (0:ℝ) 1) (c s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Bin(ℝ,m,p)).map (fun x => (x-c)/s),isProbabilityMeasure_map (by fun_prop)⟩

theorem transform (m : ℕ) (p : Set.Icc (0:ℝ) 1) (c s t : ℝ) :
    charFun (normalized m p c s : Measure ℝ) t =
      cexp (-(c:ℂ)*(((t/s:ℝ):ℂ)*Complex.I))*(1+((p:ℝ):ℂ)*(cexp (((t/s:ℝ):ℂ)*Complex.I)-1))^m := by
  let z : ℂ := ((t/s:ℝ):ℂ)*I
  rw [charFun_apply_real]
  change (∫ x : ℝ,cexp ((t:ℂ)*(x:ℂ)*Complex.I) ∂((Bin(ℝ,m,p)).map (fun x => (x-c)/s)))=_
  rw [integral_map (by fun_prop) (by fun_prop)]
  have factor (x : ℝ) : cexp ((t:ℂ)*(((x-c)/s:ℝ):ℂ)*Complex.I)=cexp (-(c:ℂ)*z)*cexp ((x:ℂ)*z) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [z];push_cast;ring
  simp_rw [factor]
  rw [integral_const_mul,binomial_exponential]

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.binomial_exponential
#print axioms Green51GaussianPlaneWindow.transform
