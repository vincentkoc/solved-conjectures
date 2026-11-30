import Green51WeightedConditioningDecay
import Green51CalibratedOmissionSlices

/-! # Uniform laws at a prescribed polynomial number of omissions -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Filter
open scoped Classical Topology

theorem room_eventually (k : ℕ → ℕ) {r : ℕ} {C : ℝ}
    (poly : ∀ᶠ n : ℕ in atTop,(k n:ℝ)≤ C*((n:ℝ)+2)^r) :
    ∀ᶠ n : ℕ in atTop,k n<(sites n).card := by
  have h := (monomial_decay k 1 0 poly).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h] with n small
  simp only [pow_one,pow_zero,mul_one] at small
  have lt : (k n:ℝ)<(2:ℝ)^n := (div_lt_one (by positivity)).mp small
  have nat : k n<2^n := by exact_mod_cast lt
  rw [sites_card]
  omega

theorem parameters (k : ℕ → ℕ) {r : ℕ} {C : ℝ}
    (poly : ∀ᶠ n : ℕ in atTop,(k n:ℝ)≤ C*((n:ℝ)+2)^r) :
    ∃ p : ℕ → ℝ,(∀ n,p n∈Set.Icc (0:ℝ) 1) ∧
      ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=k n := by
  have exists_p (n : ℕ) : ∃ p∈Set.Icc (0:ℝ) 1, k n≤(sites n).card → hole_mean n p=k n := by
    by_cases h : k n≤(sites n).card
    · obtain ⟨p,v,eq⟩ := attain_mean n (L:=(k n:ℝ)) (by positivity) (by exact_mod_cast h)
      exact ⟨p,v,fun _ => eq⟩
    · exact ⟨0,by constructor <;> norm_num,fun e => (h e).elim⟩
  choose p valid hit using exists_p
  exact ⟨p,valid,(room_eventually k poly).mono fun n h => hit n h.le⟩

theorem uniform_levels (k : ℕ → ℕ) (p : ℕ → ℝ) {r : ℕ} {C : ℝ}
    (poly : ∀ᶠ n : ℕ in atTop,(k n:ℝ)≤ C*((n:ℝ)+2)^r) (big : ∀ᶠ n : ℕ in atTop,2≤ k n)
    (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=k n) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,0< tracking n (p n) (fun D => D.card=k n) ∧
      ∀ P : Finset (Cube (n+2)) → Prop,|conditional n (k n) (p n) P-slice (sites n) (k n) P|<ε := by
  intro ε ep
  have scaled := weighted_decay k p poly mean
  have tiny : Tendsto (fun n : ℕ => budget n (p n)) atTop (𝓝 0) :=
    (monomial_decay k 4 3 poly).congr' (mean.mono fun n eq => by simp only [budget,eq])
  filter_upwards [scaled.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/256)),
    scaled.eventually (gt_mem_nhds (show 0<ε/512 by positivity)),big,valid,mean,room_eventually k poly,
    tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))] with n h₁ h₂ large v eq room low
  have h (P : Finset (Cube (n+2)) → Prop) :=
    conditional_error v.1 v.2 eq large room low.le (by linarith) P
  exact ⟨(h (fun _ => True)).1,fun P => (h P).2.trans_lt (by linarith)⟩

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.room_eventually
#print axioms Green51ConditionalPlaneRanks.parameters
#print axioms Green51ConditionalPlaneRanks.uniform_levels
