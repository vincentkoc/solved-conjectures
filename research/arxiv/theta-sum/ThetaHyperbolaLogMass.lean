import ThetaPrimitiveHyperbolaAsymptotic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Partial summation of an H log H counting function has coefficient one half on log squared. -/
noncomputable section
open Finset Real Filter Topology Asymptotics
namespace Arxiv.«2501.03234».ThetaHyperbolaLogMass
open ThetaOddHyperbolaCount (scale)

def level (n : ℕ) : ℝ := harmonic n
def stepWeight (n : ℕ) := (level (n+1)^2-level n^2)/2
def cell (F : ℕ → ℝ) (n : ℕ) := F n/((n:ℝ)*(n+1))

lemma step (n : ℕ) : stepWeight n=(level n+1/(2*((n:ℝ)+1)))/((n:ℝ)+1) := by
  unfold stepWeight level
  rw [harmonic_succ]
  push_cast
  field_simp
  ring

lemma step_nonneg (n : ℕ) : 0≤ stepWeight n := by
  rw [step]
  have z : 0≤level n := by unfold level;exact_mod_cast (show (0:ℚ)≤harmonic n by simp [harmonic];positivity)
  positivity

lemma total (N : ℕ) : ∑ n∈range N,stepWeight n=level N^2/2 := by
  induction N with
  | zero => simp [level]
  | succ N ih => rw [sum_range_succ,ih,stepWeight];ring

lemma level_top : Tendsto level atTop atTop := by
  have L := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold level
  simpa using Real.tendsto_harmonic_sub_log.add_atTop L

theorem transformed {F : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (hf : Tendsto (fun n : ℕ => F n/scale n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ n∈range N,cell F n)/level N^2) atTop (𝓝 (c/2)) := by
  let K (n : ℕ) := level n+1/(2*((n:ℝ)+1))
  have Z : Tendsto (fun n : ℕ => 1/(2*((n:ℝ)+1))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop (by norm_num)
  have ktop : Tendsto K atTop atTop := level_top.atTop_add Z
  have diff : Tendsto (fun n : ℕ => (1+log n)-K n) atTop (𝓝 (1-eulerMascheroniConstant)) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_harmonic_sub_log.add Z)
    rw [add_zero] at t
    apply t.congr
    intro n
    dsimp [K,level]
    ring
  have rat : Tendsto (fun n : ℕ => (1+log n)/K n) atTop (𝓝 1) := by
    have j := (diff.div_atTop ktop).add_const 1
    rw [zero_add] at j
    apply j.congr'
    filter_upwards [ktop.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
    ring
  have cmp : (fun n => cell F n) ~[atTop] (fun n => c*stepWeight n) := by
    apply isEquivalent_of_tendsto_one
    have l := (hf.mul rat).div_const c
    rw [mul_one,div_self hc.ne'] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change F n/scale n*((1+log n)/K n)/c=cell F n/(c*stepWeight n)
    rw [step,cell,scale]
    have S : 0<1+log n := by linarith [log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)]
    have a : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have b : (n:ℝ)+1≠0 := by positivity
    change F n/((n:ℝ)*(1+log n))*((1+log n)/K n)/c=F n/((n:ℝ)*(n+1))/(c*(K n/(n+1)))
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp [S.ne',a.ne',b]
  have sqtop : Tendsto (fun n => level n^2) atTop atTop := by simpa [pow_two] using level_top.atTop_mul_atTop₀ level_top
  have sumeq (n : ℕ) : ∑ i∈range n,c*stepWeight i=c*(level n^2/2) := by rw [←mul_sum,total]
  have sumtop : Tendsto (fun n => ∑ i∈range n,c*stepWeight i) atTop atTop := by
    simp_rw [sumeq]
    exact (sqtop.atTop_div_const (by norm_num)).const_mul_atTop hc
  have E := cmp.isLittleO.sum_range (fun n => mul_nonneg hc.le (step_nonneg n)) sumtop
  have A : (fun n => ∑ i∈range n,cell F i) ~[atTop] (fun n => ∑ i∈range n,c*stepWeight i) := by
    change (fun n => (∑ i∈range n,cell F i)-(∑ i∈range n,c*stepWeight i)) =o[atTop] _
    simpa only [Pi.sub_apply,sum_sub_distrib] using E
  have L := (isEquivalent_iff_tendsto_one (sumtop.eventually_ne_atTop 0)).mp A
  have a := L.mul_const (c/2)
  rw [one_mul] at a
  apply a.congr
  intro n
  change (∑ i∈range n,cell F i)/(∑ i∈range n,c*stepWeight i)*(c/2)=_
  rw [sumeq]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp [hc.ne']

#print axioms transformed
end Arxiv.«2501.03234».ThetaHyperbolaLogMass
