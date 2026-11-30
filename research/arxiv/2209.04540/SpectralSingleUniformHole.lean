import SpectralPackingVolumeBudget

/-! # A uniform hole for each translate of a bounded nowhere-dense set -/

namespace NowhereDenseSpectralSet.Packings
open Metric Set

private theorem hole_at {d : ℕ} {Ω : Set (Space d)} (hd : IsNowhereDense Ω)
    (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ w : Space d, ∃ a : ℝ, 0 < a ∧ ball w a ⊆ ball z r \ Ω := by
  have dense : Dense (closure Ω)ᶜ := interior_eq_empty_iff_dense_compl.mp hd
  obtain ⟨w,hw⟩ := dense.inter_open_nonempty (ball z r) isOpen_ball ⟨z,mem_ball_self hr⟩
  obtain ⟨a,ha,incl⟩ := isOpen_iff.mp (isOpen_ball.inter isClosed_closure.isOpen_compl) w hw
  exact ⟨w,a,ha,fun p hp ↦ ⟨(incl hp).1,fun h ↦ (incl hp).2 (subset_closure h)⟩⟩

private theorem finite_floor {α : Type*} (F : Finset α) (f : α → ℝ) (pos : ∀ i, 0 < f i) :
    ∃ η : ℝ, 0<η ∧ ∀ i ∈ F, η ≤ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨min (f i) a,lt_min (pos i) ha,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact min_le_left ..
    · exact (min_le_right ..).trans (he _ mem)

/-- The hole radius depends on the window and Ω, uniformly over all window centers. -/
theorem single_hole {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hd : IsNowhereDense Ω) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0<δ ∧ δ ≤ r ∧ ∀ z : Space d, ∃ w : Space d, ball w δ ⊆ ball z r \ Ω := by
  classical
  obtain ⟨R,small⟩ := (isBounded_iff_subset_ball (0:Space d)).mp hb
  have half : 0 < r/2 := half_pos hr
  obtain ⟨A,fin,cover⟩ := totallyBounded_iff.mp (isCompact_closedBall (0:Space d) (R+r)).totallyBounded
    (r/2) half
  choose w a ha excl using fun z : Space d ↦ hole_at hd z half
  obtain ⟨η,hη,bound⟩ := finite_floor fin.toFinset a ha
  refine ⟨min η r,lt_min hη hr,min_le_right ..,fun z ↦ ?_⟩
  by_cases near : z ∈ closedBall 0 (R+r)
  · obtain ⟨y,hy,zy⟩ := mem_iUnion₂.mp (cover near)
    refine ⟨w y,fun p hp ↦ ?_⟩
    have sub := excl y (ball_subset_ball ((min_le_left ..).trans (bound y (fin.mem_toFinset.mpr hy))) hp)
    refine ⟨mem_ball.mpr ((dist_triangle p y z).trans_lt ?_),sub.2⟩
    have h1 := mem_ball.mp sub.1
    have h2 := mem_ball.mp zy
    rw [dist_comm y z];linarith
  · refine ⟨z,fun p hp ↦ ⟨ball_subset_ball (min_le_right ..) hp,?_⟩⟩
    intro inside
    have a1 := mem_ball.mp (small inside)
    have a2 := mem_ball.mp (ball_subset_ball (min_le_right η r) hp)
    have za := dist_triangle z p 0
    rw [dist_comm z p] at za
    exact near (mem_closedBall.mpr (by linarith))

/-- The same radius works for all translated copies of Ω. -/
theorem translated_hole {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hd : IsNowhereDense Ω) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0<δ ∧ δ ≤ r ∧ ∀ z t : Space d, ∃ w : Space d,
      ball w δ ⊆ ball z r \ translateSet Ω t := by
  obtain ⟨δ,hδ,le,all⟩ := single_hole hb hd r hr
  refine ⟨δ,hδ,le,fun z t ↦ ?_⟩
  obtain ⟨v,sub⟩ := all (z-t)
  refine ⟨v+t,fun p hp ↦ ?_⟩
  have h : p-t ∈ ball v δ := by
    have := mem_ball.mp hp
    apply mem_ball.mpr
    rwa [dist_eq_norm,show p-t-v=p-(v+t) by abel,←dist_eq_norm]
  have res := sub h
  refine ⟨?_,res.2⟩
  simpa only [mem_ball,dist_sub_right] using res.1

end NowhereDenseSpectralSet.Packings

#print axioms NowhereDenseSpectralSet.Packings.single_hole
#print axioms NowhereDenseSpectralSet.Packings.translated_hole
