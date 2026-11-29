import Green53UniformMedianDifferences
import Green53MedianErasurePairs

/-! # All missing differences concentrate near chart antipodes after erasures -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem factor_antitone : Antitone directionFactor := by
  intro x y h
  unfold directionFactor
  have le := Real.monotone_arcsin (Real.sqrt_le_sqrt h)
  linarith [div_le_div_of_nonneg_right le Real.pi_pos.le]

theorem factor_positive {u:ℝ} (hu:u<1) : 0<directionFactor u := by
  have lt : Real.arcsin (Real.sqrt u)<Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr (by simpa using (Real.sqrt_lt_sqrt_iff_of_pos (show (0:ℝ)<1 by norm_num)).mpr hu)
  unfold directionFactor
  have h' : Real.arcsin (Real.sqrt u)/Real.pi<1/2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  linarith

theorem antipodal_holes (b:(n:ℕ)→I→V (Fin n)≃ₗ[F]V (Fin n))
    (T:(n:ℕ)→Finset (V (Fin n))) (D:ℕ→ℕ)
    (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin n,(univ.filter (fun e:I×Fin n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin n=>row (b n e.1) e.2))
    (er:Tendsto (fun n=>((T n).card:ℝ)/2^n) atTop (𝓝 0)) {v:ℝ} (hv:v<1) :
    ∀ᶠ n in atTop,∀ (c:I→V (Fin n)) (y:V (Fin n)),
      y∉(outside (b n) c (n/2) \ T n)+(outside (b n) c (n/2) \ T n) →
      ∃ i,v<flippedRate (b n) y i := by
  let q := directionFactor v ^ Fintype.card I
  have pos : 0<q := pow_pos (factor_positive hv) _
  have unif := uniform_median_profile b D sp inc disj (q/2) (by positivity)
  filter_upwards [unif,er.eventually_lt_const (show (0:ℝ)<q/4 by positivity)] with n h small c y miss
  by_contra! contrary
  have low : q ≤ ∏ i,directionFactor (flippedRate (b n) y i) := by
    unfold q
    rw [←card_univ (α:=I),←prod_const (s:=(univ:Finset I))]
    exact prod_le_prod (fun _ _=>(factor_positive hv).le) (fun i _=>factor_antitone (contrary i))
  have err := (abs_lt.mp (h c y)).1
  have erased := erase_bound (b n) c y (T n) miss
  linarith
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.factor_antitone
#print axioms Green53DirectionalPairs.factor_positive
#print axioms Green53DirectionalPairs.antipodal_holes
