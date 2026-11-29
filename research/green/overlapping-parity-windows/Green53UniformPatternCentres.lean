import Green53GaussianPatternCounts

/-! # Simultaneous lower bounds over all patterns and centres of a fixed size -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem uniform_pattern_frequency (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R D : ℕ → ℕ)
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop, ∀ (c:I → V (Fin n)) (p:P → V (Fin n)),
      η≤((univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈outside (b n) c (R n) \ T n)).card:ℝ)/(2:ℝ)^n := by
  classical
  let count (n:ℕ) (s:(I → V (Fin n))×(P → V (Fin n))) :=
    (univ.filter (fun x:V (Fin n) => ∀ u,x+s.2 u∈outside (b n) s.1 (R n) \ T n)).card
  have minimum (n:ℕ) : ∃ s, ∀ q,count n s≤count n q := by
    obtain ⟨s,_,hs⟩ := exists_min_image univ (count n) univ_nonempty
    exact ⟨s,fun q => hs q (mem_univ q)⟩
  choose s hs using minimum
  obtain ⟨η,hη,low⟩ := pattern_frequency b (fun n => (s n).1) (fun n => (s n).2) T R D a ap room sparse incidence erased
  refine ⟨η,hη,?_⟩
  filter_upwards [low] with n hn c p
  apply hn.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := hs n (c,p)
  exact_mod_cast e
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.uniform_pattern_frequency
