import FormalConjectures.Wikipedia.LonelyRunnerConjecture

/-! Odd integer numerators for positions near the antipode of the unit circle. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

abbrev Circle := AddCircle (1 : ℝ)

theorem distance_formula (x : ℝ) : dist (x : Circle) 0 = |x - (round x:ℝ)| := by
  rw [dist_zero_right,AddCircle.norm_eq]
  simp

theorem distance_le_half (x : Circle) : dist x 0 ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period (1:ℝ) (x:=x) one_ne_zero

theorem odd_approximation (x ε : ℝ) (h : 1/2-ε ≤ dist (x : Circle) 0) :
    ∃ a : ℤ, Odd a ∧ |2*x-a| ≤ 2*ε := by
  rw [distance_formula] at h
  have hu := abs_sub_round x
  by_cases hs : 0 ≤ x-(round x:ℝ)
  · refine ⟨2*round x+1,⟨round x,rfl⟩,?_⟩
    rw [abs_of_nonneg hs] at h hu
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨2*(round x-1)+1,⟨round x-1,rfl⟩,?_⟩
    rw [abs_of_neg (lt_of_not_ge hs)] at h hu
    push_cast
    rw [abs_le]
    constructor <;> linarith

theorem candidate_le {k : ℕ} (hk : 0<k) (v : Fin k → ℤ) (t : Circle) (δ : ℝ)
    (h : ∀ i, δ ≤ dist (v i • t) 0) : δ ≤ deltaTuple v := by
  apply le_csSup _ (show δ ∈ {d : ℝ | ∃ t : Circle, ∀ i, d ≤ dist (v i • t) 0} from ⟨t,h⟩)
  refine ⟨1/2,?_⟩
  rintro d ⟨u,hu⟩
  exact (hu ⟨0,hk⟩).trans (distance_le_half _)

theorem delta_le_half {k : ℕ} (hk : 0<k) (v : Fin k → ℤ) : deltaTuple v ≤ 1/2 := by
  apply csSup_le (show (Set.Nonempty {d : ℝ | ∃ t : Circle, ∀ i, d ≤ dist (v i • t) 0}) from
    ⟨0,0,fun _ => dist_nonneg⟩)
  rintro d ⟨t,ht⟩
  exact (ht ⟨0,hk⟩).trans (distance_le_half _)

theorem near_time {k : ℕ} (v : Fin k → ℤ) {δ : ℝ} (h : δ < deltaTuple v) :
    ∃ t : Circle, ∀ i, δ < dist (v i • t) 0 := by
  by_contra! hn
  apply h.not_ge
  apply csSup_le (show (Set.Nonempty {d : ℝ | ∃ t : Circle, ∀ i, d ≤ dist (v i • t) 0}) from
    ⟨0,0,fun _ => dist_nonneg⟩)
  rintro d ⟨t,ht⟩
  obtain ⟨i,hi⟩ := hn t
  exact (ht i).trans hi

#print axioms LonelyRunnerConjecture.HalfScale.odd_approximation
#print axioms LonelyRunnerConjecture.HalfScale.candidate_le
#print axioms LonelyRunnerConjecture.HalfScale.delta_le_half
#print axioms LonelyRunnerConjecture.HalfScale.near_time

end LonelyRunnerConjecture.HalfScale
