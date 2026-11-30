import Green51PlaneThresholdErrors
import Green51PlaneSamplingOrder

/-! # Global hyperplane bounds by monotone calibration -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw
open scoped Classical

theorem global_bounds {n : ℕ} (large : 1≤n) {p g : ℝ} (lo : 0≤p) (hi : p≤1)
    (pos : 0<g) (room : 4*g≤(n:ℝ)+2) (small : budget_ceiling n≤1/1024) :
    (hole_mean n p+g≤(n:ℝ)+2 →
      1-2*((n:ℝ)+2)/g^2-32*Real.sqrt (budget_ceiling n)≤chance n p) ∧
    ((n:ℝ)+2+2*g≤hole_mean n p →
      chance n p≤2*((n:ℝ)+2)/g^2+4/(2:ℝ)^⌊g⌋₊+32*Real.sqrt (budget_ceiling n)) := by
  have cap : 2*((n:ℝ)+2)≤(sites n).card := by
    have h : 2*(n+2)≤(sites n).card := by rw [sites_card]; have : n<2^n := Nat.lt_two_pow_self; omega
    exact_mod_cast h
  have npos : (1:ℝ)≤n := by exact_mod_cast large
  constructor
  · intro lower
    obtain ⟨r,hr,mean⟩ := attain_mean n (L:=(n:ℝ)+2-g) (by linarith) (by linarith)
    have ord : r≤p := by
      by_contra! bad
      have lt := mean_strict n (show p∈Set.Icc (0:ℝ) 1 from ⟨lo,hi⟩) hr bad
      linarith
    have h := reference_lower hr.1 hr.2 pos (by rw [mean]; linarith) (by rw [mean]; linarith)
      small (by rw [mean]; linarith)
    exact h.trans (plane_mono n hr.1 ord hi)
  · intro upper
    obtain ⟨r,hr,mean⟩ := attain_mean n (L:=(n:ℝ)+2+2*g) (by linarith) (by linarith)
    have ord : p≤r := by
      by_contra! bad
      have lt := mean_strict n hr (show p∈Set.Icc (0:ℝ) 1 from ⟨lo,hi⟩) bad
      linarith
    have h := reference_upper hr.1 hr.2 pos (by rw [mean]; linarith) (by rw [mean]; linarith)
      small (by rw [mean])
    exact (plane_mono n lo ord hr.2).trans h

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.global_bounds
