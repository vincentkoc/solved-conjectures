import ThetaHardyPowerDyadic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Elementary pole and error term for the exact ordinary-prime signed power mean. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerCenter
open ThetaHardyPowerReflection

def profile (d x : ℝ) := (2*x+1)^(-(1+d))

lemma series {d : ℝ} (hd : 0<d) : HasSum (fun k : ℕ => profile d k) (center d) := by
  let f (n : ℕ) : ℝ := if n%2=1 then (1/(n : ℝ))^(1+d) else 0
  have hsum : Summable (fun n : ℕ => (n : ℝ)^(-(1+d))) := Real.summable_nat_rpow.mpr (by linarith)
  have ho := hsum.comp_injective (i:=fun k : ℕ => 2*k+1) (fun a b h => by dsimp at h;omega)
  have hf (k : ℕ) : f (2*k+1)=profile d k := by
    unfold profile
    rw [rpow_neg (by positivity : (0:ℝ)≤2*k+1)]
    simp [f,one_div,inv_rpow (by positivity : (0:ℝ)≤2*k+1)]
  have hfo : Summable (fun k : ℕ => f (2*k+1)) := by
    apply ho.congr
    intro k
    simp [hf,profile]
  have hfe : Summable (fun k : ℕ => f (2*k)) := by simp [f]
  have he := tsum_even_add_odd (f:=f) hfe hfo
  have he₀ : (∑' k : ℕ, f (2*k))=0 := by simp [f]
  rw [he₀,zero_add] at he
  have hc : center d=∑' n, f n := center_odd hd
  rw [hc,← he]
  simpa only [hf] using hfo.hasSum

lemma integral_value {d : ℝ} (hd : 0<d) (N : ℕ) :
    ∫ x in (0:ℝ)..N, profile d x = (1-(2*(N:ℝ)+1)^(-d))/(2*d) := by
  unfold profile
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => (x+1)^(-(1+d))) (by norm_num : (2:ℝ)≠0),
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x^(-(1+d))) 1, mul_zero,zero_add]
  rw [integral_rpow (Or.inr ⟨by linarith,?_⟩),show -(1+d)+1= -d by ring,one_rpow,smul_eq_mul]
  · ring
  · rw [Set.uIcc_of_le (by linarith only [Nat.cast_nonneg (α:=ℝ) N] : 1≤2*(N:ℝ)+1)]
    simp

theorem bounds {d : ℝ} (hd : 0<d) : 1/(2*d) ≤ center d ∧ center d≤1+1/(2*d) := by
  have hsum := (series hd).tendsto_sum_nat
  let A (N : ℕ) := ∑ k ∈ range N, profile d k
  let I (N : ℕ) := (1-(2*(N:ℝ)+1)^(-d))/(2*d)
  have hi : Tendsto I atTop (𝓝 (1/(2*d))) := by
    have hN : Tendsto (fun N : ℕ => 2*(N:ℝ)+1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_rpow_neg_atTop hd).comp hN)).div_const (2*d)
    simpa only [I,Function.comp_def,sub_zero] using h
  have ha (N : ℕ) : AntitoneOn (profile d) (Set.Icc (0:ℝ) (0+N)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (by linarith only [hx.1]) (by linarith) (by linarith)
  have hlow (N : ℕ) : I N ≤ A N := by
    have h := (ha N).integral_le_sum
    simpa only [zero_add,integral_value hd] using h
  have hu (N : ℕ) : A (N+1)≤1+I N := by
    have h := (ha N).sum_le_integral
    simp only [zero_add,integral_value hd] at h
    unfold A
    rw [sum_range_succ']
    have h₀ : profile d 0=1 := by simp [profile]
    rw [Nat.cast_zero,h₀]
    change _ ≤ 1+(1-(2*(N:ℝ)+1)^(-d))/(2*d)
    linarith only [h]
  exact ⟨le_of_tendsto_of_tendsto' hi hsum hlow,
    le_of_tendsto_of_tendsto' (hsum.comp (tendsto_add_atTop_nat 1)) (hi.const_add 1) hu⟩

theorem residue : Tendsto (fun d : ℝ => d*center d) (𝓝[>] 0) (𝓝 ((1:ℝ)/2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ)/2) (h:=fun d : ℝ => d+1/2)
    tendsto_const_nhds (by simpa only [zero_add,id_eq] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).add_const ((1:ℝ)/2))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0<d := hd
    have h := mul_le_mul_of_nonneg_left (bounds hd').1 hd'.le
    field_simp at h ⊢
    linarith only [h]
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0<d := hd
    have h := mul_le_mul_of_nonneg_left (bounds hd').2 hd'.le
    have eq : d*(1+1/(2*d))=d+1/2 := by field_simp
    linarith only [h,eq]

#print axioms bounds
#print axioms residue
end Arxiv.«2501.03234».ThetaHardyPowerCenter
