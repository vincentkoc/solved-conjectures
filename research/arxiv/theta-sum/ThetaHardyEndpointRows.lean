import ThetaHaarUnitLevel
import ThetaRowCorrelations
import Mathlib.MeasureTheory.Function.L2Space

/-! The Haar Gram matrix of the reciprocal rows agrees with the finite residue kernel. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace
namespace Arxiv.«2501.03234».ThetaHardyEndpointRows
open ThetaRowCorrelations ThetaConditionalRows ThetaPeriodMeans ThetaProfiniteUnits

local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩

abbrev H := G →₂[haar] ℝ

def lift (T : ℕ) (f : ℕ → ℝ) : H :=
  ((continuous_cylinder T f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp _

lemma lift_ae (T : ℕ) (f : ℕ → ℝ) : (fun x => lift T f x) =ᵐ[haar] cylinder T f := MemLp.coeFn_toLp _

def term (b K : ℕ) : H := lift b (row b K)
def sections (T : ℕ) (K : ℕ → ℕ) (a : ℕ → ℝ) : H :=
  ∑ b ∈ Icc 2 T,(a b/b) • term b (K b)

lemma vanishes {n b : ℕ} (h : ¬n.Coprime b) (K : ℕ) : row b K n=0 := by
  simp [row,wave_of_not_coprime h]

lemma supported {b c : ℕ} (K J : ℕ) (n : ℕ) :
    (if n.Coprime (b.lcm c) then row b K n*row c J n else 0)=row b K n*row c J n := by
  split_ifs with h
  · rfl
  · by_cases hb : n.Coprime b
    · have hc : ¬n.Coprime c := fun hc => h ((hb.mul_right hc).coprime_dvd_right (Nat.lcm_dvd_mul b c))
      simp [vanishes hc]
    · simp [vanishes hb]

theorem gram {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (K J : ℕ) :
    |⟪term b K,term c J⟫|/((b:ℝ)*c)=kernel b c K J := by
  let T := max b c
  let L := b.lcm c
  let : NeZero L := ⟨(Nat.lcm_pos hb hc).ne'⟩
  let f := fun n => row b K n*row c J n
  have p : OnMod L f := fun n => congrArg₂ (·*·)
    (onMod_lift (Nat.dvd_lcm_left b c) (row_onMod b K) n)
    (onMod_lift (Nat.dvd_lcm_right b c) (row_onMod c J) n)
  have H : ⟪term b K,term c J⟫=unitMean L f := by
    rw [MeasureTheory.L2.inner_def,←unitMean_lift (Nat.lcm_dvd
      (Nat.dvd_factorial hb (le_max_left b c)) (Nat.dvd_factorial hc (le_max_right b c))) p,←integral_cylinder]
    apply integral_congr_ae
    filter_upwards [lift_ae b (row b K),lift_ae c (row c J)] with x he he'
    change (term c J x)*(term b K x)=_
    rw [show term b K x=cylinder b (row b K) x from he,
      show term c J x=cylinder c (row c J) x from he']
    rw [cylinder_lift (le_max_left b c) (onMod_lift (Nat.dvd_factorial hb le_rfl) (row_onMod b K)),
      cylinder_lift (le_max_right b c) (onMod_lift (Nat.dvd_factorial hc le_rfl) (row_onMod c J))]
    exact mul_comm _ _
  rw [H,unitMean_mean,show (fun n => if n.Coprime L then f n else 0)=f from funext (supported K J),
    abs_mul,abs_of_nonneg (show 0 ≤ (L:ℝ)/L.totient by positivity)]
  rfl

theorem uniform_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (K : ℕ → ℕ) (a : ℕ → ℝ) (B : ℝ),
    0 ≤ B → (∀ b ∈ Icc 2 T, |a b| ≤ B*denominatorWeight b) → ‖sections T K a‖ ≤ B*C := by
  obtain ⟨C,hC,HC⟩ := weighted_kernel_sum
  refine ⟨√C,sqrt_nonneg _,?_⟩
  intro T K a B hB h
  have entry (b) (hb : b∈Icc 2 T) (c) (hc : c∈Icc 2 T) :
      ⟪(a b/b) • term b (K b),(a c/c) • term c (K c)⟫ ≤
        B^2*(denominatorWeight b*denominatorWeight c*kernel b c (K b) (K c)) := by
    have b0 : 0 < b := by have := (mem_Icc.mp hb).1;omega
    have c0 : 0 < c := by have := (mem_Icc.mp hc).1;omega
    rw [real_inner_smul_left,real_inner_smul_right]
    apply (le_abs_self _).trans
    simp only [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c)]
    have m := mul_le_mul (h _ hb) (h _ hc) (abs_nonneg _) (mul_nonneg hB (by unfold denominatorWeight;positivity))
    have g := gram b0 c0 (K b) (K c)
    have k : 0 ≤ kernel b c (K b) (K c) := by rw [←g];positivity
    calc
      _ = (|a b| * |a c|)*kernel b c (K b) (K c) := by rw [←g];ring
      _ ≤ (B*denominatorWeight b*(B*denominatorWeight c))*kernel b c (K b) (K c) := mul_le_mul_of_nonneg_right m k
      _ = _ := by ring
  have hsq : ‖sections T K a‖^2 ≤ B^2*C := by
    rw [←real_inner_self_eq_norm_sq,sections,sum_inner]
    simp only [inner_sum]
    apply (sum_le_sum fun b hb => sum_le_sum fun c hc => entry b hb c hc).trans
    simp_rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (HC T K) (sq_nonneg B)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (sqrt_nonneg _))).mp (by rwa [mul_pow,sq_sqrt hC])

#print axioms gram
#print axioms uniform_bound
end Arxiv.«2501.03234».ThetaHardyEndpointRows
