import Green53TypicalDirectionCounts
import Green53UniformMedianDifferences
import Green53MedianHoleCounts

/-! # Typical median representations and the exceptional shift count -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem factor_half : directionFactor (1/2)=1/4 := by
  have eq : Real.sqrt (1/2) = Real.sqrt 2/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤1/2 by norm_num),Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),
      Real.sqrt_nonneg (1/2),Real.sqrt_nonneg 2]
  unfold directionFactor
  rw [eq,←sin_pi_div_four,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp <;> norm_num

theorem typical_median_directions (b:(n:ℕ)→I→V (Fin n)≃ₗ[F]V (Fin n)) (D:ℕ→ℕ)
    (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin n,(univ.filter (fun e:I×Fin n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin n=>row (b n e.1) e.2))
    {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ, 0≤C ∧ ∀ᶠ n in atTop,
      ((univ.filter (fun y:V (Fin n)=>∃ c:I→V (Fin n), ε≤|medianFraction (b n) c y-(1/4)^Fintype.card I|)).card:ℝ)/(2:ℝ)^n≤C/n := by
  classical
  let F (u:I→ℝ) := ∏ i,directionFactor (u i)
  have cont : Continuous F := by unfold F directionFactor; fun_prop
  have base : F (fun _=>1/2)=(1/4)^Fintype.card I := by simp only [F,factor_half,prod_const,card_univ]
  have e2 : 0<ε/2 := by positivity
  obtain ⟨δ,dp,close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=fun _=>1/2)) (ε/2) e2
  obtain uniform := uniform_median_profile b D sp inc disj (ε/2) e2
  refine ⟨(Fintype.card I:ℝ)/(4*δ^2),by positivity,?_⟩
  filter_upwards [uniform,eventually_gt_atTop (0:ℕ)] with n h np
  have sub : univ.filter (fun y:V (Fin n)=>∃ c:I→V (Fin n), ε≤|medianFraction (b n) c y-(1/4)^Fintype.card I|) ⊆ atypical (b n) δ := by
    intro y hy
    obtain ⟨c,hc⟩ := (mem_filter.mp hy).2
    by_contra miss
    have all : ∀ i, |flippedRate (b n) y i-1/2|<δ := by
      intro i
      by_contra! hi
      exact miss (mem_filter.mpr ⟨mem_univ _,i,hi⟩)
    have near : dist (flippedRate (b n) y) (fun _=>1/2)<δ :=
      (dist_pi_lt_iff dp).mpr (fun i=>by simpa [Real.dist_eq] using all i)
    have sm := close near
    rw [Real.dist_eq,base] at sm
    have tri := abs_sub_le (medianFraction (b n) c y) (F (flippedRate (b n) y)) ((1/4)^Fintype.card I)
    have sm' := h c y
    change |medianFraction (b n) c y-F (flippedRate (b n) y)|<ε/2 at sm'
    linarith
  apply (div_le_div_of_nonneg_right (show (_:ℝ)≤((atypical (b n) δ).card:ℝ) by exact_mod_cast card_le_card sub) (by positivity)).trans
  simpa only [div_div] using atypical_bound (b n) np dp
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.factor_half
#print axioms Green53DirectionalPairs.typical_median_directions
