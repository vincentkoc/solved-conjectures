import Green53MedianAntipodalHoles
import Green53AntipodalGeneratingFunction

/-! # Subexponential number of missing median differences, uniformly after erasures -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I:Type*} [Fintype I] [DecidableEq I]

noncomputable def missingDirections {n:ℕ} (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (c:I→V (Fin n)) (T:Finset (V (Fin n))) :=
  let S := outside b c (n/2) \ T
  univ \ (S+S)

theorem zero_and_one {n:ℕ} (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (y:V (Fin n)) (i:I) :
    zeroDigits (b i y)+hammingDist (b i y) 0=n := by
  have h := partition_count b y i
  simpa [zeroDigits,splitCount,hammingDist] using h

theorem mass_parameters {ε:ℝ} (ep:0<ε) : ∃ M δ:ℝ,0≤M ∧ 0<δ ∧
    M*δ+Real.log (1+exp (-M))≤ε := by
  let M := max 1 (log (2/ε))
  have mp : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have el : exp (-M) ≤ ε/2 := by
    have le : log (2/ε)≤M := le_max_right _ _
    calc
      exp (-M) ≤ exp (-log (2/ε)) := exp_le_exp.mpr (neg_le_neg le)
      _ = ε/2 := by rw [exp_neg,exp_log (by positivity)]; field_simp
  refine ⟨M,ε/(2*M),mp.le,by positivity,?_⟩
  have logbd := log_le_sub_one_of_pos (show 0<1+exp (-M) by positivity)
  have cancel : M*(ε/(2*M))=ε/2 := by field_simp
  linarith

theorem small_missing_set (b:(n:ℕ)→I→V (Fin n)≃ₗ[F]V (Fin n))
    (T:(n:ℕ)→Finset (V (Fin n))) (D:ℕ→ℕ)
    (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin n,(univ.filter (fun e:I×Fin n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin n=>row (b n e.1) e.2))
    (er:Tendsto (fun n=>((T n).card:ℝ)/2^n) atTop (𝓝 0)) {ε:ℝ} (ep:0<ε) :
    ∀ᶠ n in atTop,∀ c:I→V (Fin n),((missingDirections (b n) c (T n)).card:ℝ)≤Fintype.card I*exp (ε*n) := by
  classical
  obtain ⟨M,δ,mn,dp,cost⟩ := mass_parameters ep
  have near := antipodal_holes b T D sp inc disj er (v:=1-δ) (by linarith)
  filter_upwards [near,eventually_gt_atTop (0:ℕ)] with n hn np c
  let E (i:I) := univ.filter (fun y:V (Fin n)=>(zeroDigits (b n i y):ℝ)≤δ*n)
  have sub : missingDirections (b n) c (T n) ⊆ univ.biUnion E := by
    intro y hy
    obtain ⟨i,hi⟩ := hn c y (mem_sdiff.mp hy).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have sum : (zeroDigits (b n i y):ℝ)+(hammingDist (b n i y) 0:ℝ)=n := by exact_mod_cast zero_and_one (b n) y i
    have bd := (lt_div_iff₀ (show (0:ℝ)<n by exact_mod_cast np)).mp hi
    linarith
  have cnt : ((missingDirections (b n) c (T n)).card:ℝ)≤∑ i:I,((E i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
  have per (i:I) : ((E i).card:ℝ)≤exp (ε*n) := by
    apply (chart_small_digits (b n i) mn).trans
    calc
      exp (M*δ*n)*(1+exp (-M))^n = exp ((M*δ+log (1+exp (-M)))*n) := by
        rw [add_mul,exp_add,mul_comm (log _) _,exp_nat_mul,exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _))
  exact cnt.trans ((sum_le_sum (fun i _=>per i)).trans_eq (by simp))
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.missingDirections
#print axioms Green53DirectionalPairs.zero_and_one
#print axioms Green53DirectionalPairs.mass_parameters
#print axioms Green53DirectionalPairs.small_missing_set
