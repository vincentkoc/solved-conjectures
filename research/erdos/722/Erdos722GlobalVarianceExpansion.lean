import Erdos722OverlapVarianceBrackets

/-! The first two coefficients of the variance-to-mean correction at growing orders. -/
namespace Erdos722.GlobalOverlap
open Real Filter Topology
noncomputable section

private def revDen (u : ℝ) := (1-3*u)*(1-4*u)*(1-6*u)*(1-7*u)*(1-8*u)*(1-9*u)
private def leadNum (u : ℝ) := 16-300*u+2084*u^2-6312*u^3+6912*u^4
private def nextNum (u : ℝ) := 292-6828*u+63368*u^2-290592*u^3+655488*u^4-580608*u^5

private theorem normalized {x : ℝ} (h : 10≤x) :
    x^2*correction x=leadNum (1/x)/revDen (1/x) ∧
    x*(x^2*correction x-16)=nextNum (1/x)/revDen (1/x) := by
  have nz : x≠0 := by linarith
  let u := 1/x
  have dn : denominator x=x^6*revDen u := by unfold denominator revDen;dsimp only [u];field_simp [nz]
  have nm : numerator x=x^4*leadNum u := by unfold numerator leadNum;dsimp only [u];field_simp [nz]
  have dz : revDen u≠0 := fun z => (denominator_pos h).ne' (by rw [dn,z,mul_zero])
  have one : x^2*correction x=leadNum u/revDen u := by rw [correction,dn,nm];field_simp [nz,dz]
  have diff : leadNum u=16*revDen u+u*nextNum u := by unfold leadNum revDen nextNum;ring
  have ux : x*u=1 := by dsimp only [u];field_simp
  refine ⟨one,?_⟩
  calc x*(x^2*correction x-16) = (x*u)*nextNum u/revDen u := by rw [one,diff];field_simp [dz];ring
       _ = _ := by rw [ux,one_mul]

theorem correction_limits :
    Tendsto (fun v : ℕ => (v:ℝ)^2*correction v) atTop (𝓝 16) ∧
    Tendsto (fun v : ℕ => (v:ℝ)*((v:ℝ)^2*correction v-16)) atTop (𝓝 292) := by
  have inv : Tendsto (fun v : ℕ => 1/(v:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have dn : revDen 0≠0 := by norm_num [revDen]
  have lead : Continuous leadNum := by unfold leadNum; fun_prop
  have next : Continuous nextNum := by unfold nextNum; fun_prop
  have den : Continuous revDen := by unfold revDen; fun_prop
  have a : ContinuousAt (fun u => leadNum u/revDen u) 0 := lead.continuousAt.div den.continuousAt dn
  have b : ContinuousAt (fun u => nextNum u/revDen u) 0 := next.continuousAt.div den.continuousAt dn
  have aa := a.tendsto.comp inv
  have bb := b.tendsto.comp inv
  norm_num [Function.comp_def,leadNum,nextNum,revDen] at aa bb
  constructor
  · apply aa.congr'
    filter_upwards [eventually_ge_atTop 10] with v hv
    simpa [leadNum,revDen] using (normalized (x:=v) (by exact_mod_cast hv)).1.symm
  · apply bb.congr'
    filter_upwards [eventually_ge_atTop 10] with v hv
    simpa [nextNum,revDen] using (normalized (x:=v) (by exact_mod_cast hv)).2.symm

#print axioms correction_limits
end
end Erdos722.GlobalOverlap
