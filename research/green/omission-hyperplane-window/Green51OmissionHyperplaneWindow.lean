import Green51LargestPlaneEvent
import Green51RelativeVacancyThreshold

/-! # The threshold for a hyperplane in a Bernoulli binary self-sumset -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Filter
open scoped Classical Pointwise Topology

noncomputable def source_probability (n : ℕ) (p : ℝ) :=
  prob p (univ : Finset (Cube (n+2))) (fun A =>
    n+1≤ maxCosetDim Bit (Cube (n+2)) ((A+A : Finset _) : Set _))

theorem source_eq (n : ℕ) (p : ℝ) : source_probability n p=chance n p := by
  apply expect_congr_on
  intro A _
  have iff := largest_dimension_event A
  by_cases h : contains_plane A
  · simp only [if_pos h,if_pos (iff.mp h)]
  · simp only [if_neg h,if_neg (fun t => h (iff.mpr t))]

theorem original (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop, p n∈Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0<ε) :
    ((∀ᶠ n : ℕ in atTop,hole_mean n (p n)≤(1-ε)*((n:ℝ)+2)) →
      Tendsto (fun n : ℕ => source_probability n (p n)) atTop (𝓝 1)) ∧
    ((∀ᶠ n : ℕ in atTop,(1+ε)*((n:ℝ)+2)≤hole_mean n (p n)) →
      Tendsto (fun n : ℕ => source_probability n (p n)) atTop (𝓝 0)) := by
  simpa only [source_eq] using relative_threshold p valid he

theorem binomial_cdf (q : ℝ) (n k : ℕ) :
    below q n k=∑ j∈range ((sites n).card+1), (((sites n).card.choose j:ℕ):ℝ)*
      (q^j*(1-q)^((sites n).card-j)*(if j<k then 1 else 0)) := by
  have e := sum_powerset_apply_card (x:=sites n)
    (fun j => q^j*(1-q)^((sites n).card-j)*(if j<k then (1:ℝ) else 0))
  have defn : below q n k=expect q (sites n) (fun D => if D.card<k then (1:ℝ) else 0) := by
    apply expect_congr_on
    intro D _
    by_cases h : D.card<k <;> simp only [h,if_true,if_false]
  rw [defn]
  simpa only [Green51GrowingOmissionLaw.expect,Green39WeightedSubsetAverage.avg,nsmul_eq_mul] using e

theorem finite_window {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p)
    (small : budget n p≤1/1024) (t : ℕ) :
    below (vacancy n p) n (n+2)-32*Real.sqrt (budget n p)≤ source_probability n p ∧
    source_probability n p≤below (vacancy n p) n (n+2+t)+4/(2:ℝ)^t+32*Real.sqrt (budget n p) := by
  rw [source_eq]
  exact physical_window lo hi live small t

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.source_probability
#print axioms Green51OmissionHyperplaneWindow.source_eq
#print axioms Green51OmissionHyperplaneWindow.original
#print axioms Green51OmissionHyperplaneWindow.binomial_cdf
#print axioms Green51OmissionHyperplaneWindow.finite_window
