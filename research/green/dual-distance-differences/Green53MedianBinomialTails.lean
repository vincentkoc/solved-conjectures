import Green53MedianHoleCounts
import Green53TypicalDirectionCounts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Two-sided binomial deviation counts for the chart weights of shifts -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts Green53DirectionalPairs
open scoped Classical
variable {n:ℕ} {I:Type*} [Fintype I] [DecidableEq I]

theorem tilt_bound (δ:ℝ) :
    exp (4*δ*(1/2-δ))*(1+exp (-(4*δ))) ≤ 2*exp (-(2*δ^2)) := by
  calc
    _ = exp (-(4*δ^2))*(2*cosh (2*δ)) := by
      rw [cosh_eq]
      ring_nf
      simp only [mul_add,add_mul,←exp_add]
      ring_nf
    _ ≤ exp (-(4*δ^2))*(2*exp ((2*δ)^2/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by norm_num)) (exp_pos _).le
    _ = _ := by rw [←mul_assoc,mul_comm (exp _) 2,mul_assoc,←exp_add]; congr 2; ring

theorem low_zeros {δ:ℝ} (dp:0≤δ) :
    ((univ.filter (fun v:V (Fin n)=>(zeroDigits v:ℝ)≤(1/2-δ)*n)).card:ℝ)≤
      2^n*exp (-(2*δ^2)*(n:ℝ)) := by
  have bound := small_digits (n:=n) (δ:=1/2-δ) (M:=4*δ) (by positivity)
  rw [mul_comm (4*δ*(1/2-δ)),exp_nat_mul,←mul_pow] at bound
  apply bound.trans
  apply (pow_le_pow_left₀ (by positivity) (tilt_bound δ) n).trans_eq
  rw [mul_pow,mul_comm (-(2*δ^2)),exp_nat_mul]

theorem flip_zero_count (x:V (Fin n)) : zeroDigits (x+1)=hammingDist x 0 := by
  classical
  have bit (a:F) : a+1=0 ↔ a≠0 := by revert a;decide
  simp [zeroDigits,hammingDist,bit]

theorem half_tails (b:V (Fin n)≃ₗ[F]V (Fin n)) {δ:ℝ} (dp:0<δ) (hn:0<n) :
    ((univ.filter (fun y:V (Fin n)=>δ≤|(hammingDist (b y) 0:ℝ)/n-1/2|)).card:ℝ) ≤
      2*(2^n*exp (-(2*δ^2)*(n:ℝ))) := by
  classical
  let L := univ.filter (fun v:V (Fin n)=>(zeroDigits v:ℝ)≤(1/2-δ)*n)
  let S := univ.filter (fun y:V (Fin n)=> b y∈L)
  let T := univ.filter (fun y:V (Fin n)=> b y+1∈L)
  have sc : S.card=L.card := by
    apply card_bij' (fun y _=>b y) (fun v _=>b.symm v) <;> simp [S]
  have flip (v:V (Fin n)) : v+1+1=v := by rw [add_assoc,ZModModule.add_self,add_zero]
  have tc : T.card=L.card := by
    apply card_bij' (fun y _=>b y+1) (fun v _=>b.symm (v+1)) <;> simp [T,flip]
  have sub : univ.filter (fun y:V (Fin n)=>δ≤|(hammingDist (b y) 0:ℝ)/n-1/2|) ⊆ S∪T := by
    intro y hy
    have eq : zeroDigits (b y)+hammingDist (b y) 0=n := by
      simpa using zero_and_one (fun _:Unit=>b) y ()
    have sum : (zeroDigits (b y):ℝ)+(hammingDist (b y) 0:ℝ)=n := by exact_mod_cast eq
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    have h := (mem_filter.mp hy).2
    by_cases up : 0≤(hammingDist (b y) 0:ℝ)/n-1/2
    · apply mem_union_left
      simp only [S,L,mem_filter,mem_univ,true_and]
      rw [abs_of_nonneg up] at h
      have d := (le_div_iff₀ pos).mp (show δ+1/2≤(hammingDist (b y) 0:ℝ)/n by linarith)
      nlinarith
    · apply mem_union_right
      simp only [T,L,mem_filter,mem_univ,true_and,flip_zero_count]
      rw [abs_of_neg (lt_of_not_ge up)] at h
      exact (div_le_iff₀ pos).mp (by linarith)
  have count := (card_le_card sub).trans (card_union_le S T)
  rw [sc,tc] at count
  have hc : (((univ.filter (fun y:V (Fin n)=>δ≤|(hammingDist (b y) 0:ℝ)/n-1/2|)).card):ℝ)≤L.card+L.card := by exact_mod_cast count
  have l : (L.card:ℝ)≤_ := low_zeros (n:=n) dp.le
  linarith

theorem atypical_exponential (b:I→V (Fin n)≃ₗ[F]V (Fin n)) {δ:ℝ} (dp:0<δ) (hn:0<n) :
    ((atypical b δ).card:ℝ)≤Fintype.card I*(2*(2^n*exp (-(2*δ^2)*(n:ℝ)))) := by
  classical
  let C (i:I) := univ.filter (fun y:V (Fin n)=>δ≤|(hammingDist (b i y) 0:ℝ)/n-1/2|)
  have sub : atypical b δ ⊆ univ.biUnion C := by
    intro y hy
    obtain ⟨i,hi⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hc : ((atypical b δ).card:ℝ)≤ ∑ i:I,((C i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  apply hc.trans
  exact (sum_le_sum (fun i _=>half_tails (b i) dp hn)).trans_eq (by simp)

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.tilt_bound
#print axioms Green53DualDistancePairs.low_zeros
#print axioms Green53DualDistancePairs.flip_zero_count
#print axioms Green53DualDistancePairs.half_tails
#print axioms Green53DualDistancePairs.atypical_exponential
