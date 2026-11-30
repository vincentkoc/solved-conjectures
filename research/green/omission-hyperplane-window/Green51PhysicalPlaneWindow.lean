import Green51BinomialPlaneWindow
import Green51MissingPlaneRecognition
import Green51GrowingOmissionLaw

/-! # The full binary sumset hyperplane event and binomial vacancy thresholds -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles
open scoped Classical Pointwise

theorem physical_event (n : ℕ) (p : ℝ) :
    prob p (univ : Finset (Cube (n+2))) contains_plane =
      expect p univ (fun A => if enclosed (sites n∩omitted A) then 1 else 0) := by
  apply expect_congr_on
  intro A _
  by_cases h : contains_plane A
  · simp [h,(contains_plane_iff A).mp h]
  · simp [h,show ¬enclosed (sites n∩omitted A) from fun e => h ((contains_plane_iff A).mpr e)]

theorem physical_comparison {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p)
    (small : budget n p≤1/1024) :
    |prob p (univ : Finset (Cube (n+2))) contains_plane-prob (vacancy n p) (sites n) enclosed|
      ≤32*Real.sqrt (budget n p) := by
  rw [physical_event]
  exact mesoscopic_rate lo hi live small (fun D => if enclosed D then 1 else 0)
    (fun D => by split <;> norm_num)

theorem physical_window {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p)
    (small : budget n p≤1/1024) (t : ℕ) :
    below (vacancy n p) n (n+2)-32*Real.sqrt (budget n p)≤
      prob p (univ : Finset (Cube (n+2))) contains_plane ∧
    prob p (univ : Finset (Cube (n+2))) contains_plane≤
      below (vacancy n p) n (n+2+t)+4/(2:ℝ)^t+32*Real.sqrt (budget n p) := by
  have δ := abs_le.mp (physical_comparison lo hi live small)
  obtain ⟨a,b⟩ := single_cell_unit lo hi
  obtain ⟨lb,ub⟩ := finite_count_window (q:=vacancy n p) (pow_nonneg a _) (pow_le_one₀ a b) n t
  exact ⟨by linarith,by linarith⟩

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.physical_event
#print axioms Green51OmissionHyperplaneWindow.physical_comparison
#print axioms Green51OmissionHyperplaneWindow.physical_window
