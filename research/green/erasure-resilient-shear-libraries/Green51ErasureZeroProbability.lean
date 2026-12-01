import Green51ShearErasureMatrixLaw
import Green51SurvivingOrbitTails

/-! # Zero-count bounds from the two rational moments -/

open scoped Pointwise

open Finset Green51SparseOrbitCounts Green51BalancedOmissions Green51RandomFrobeniusShears
open scoped Classical BigOperators

namespace Green51ShearErasureCodes

theorem zero_event_bounds {X : Type*} [Fintype X] [Nonempty X] (w : X → ℕ) {μ h : ℚ} (pos : 0<μ)
    (first : finite_mean (fun x => (w x:ℝ))=(μ:ℝ))
    (second : finite_mean (fun x => (w x:ℝ)^2)=(μ:ℝ)*((μ:ℝ)+1-(h:ℝ))) :
    let p := event_mean (fun x => w x=0)
    1-(μ:ℝ)≤p ∧ p*((μ:ℝ)+1-(h:ℝ))≤1-(h:ℝ) := by
  classical
  have f : (∑ x,(w x:ℚ))/Fintype.card X=μ := by
    apply (Rat.cast_inj (α:=ℝ)).mp
    push_cast
    exact first
  have s : (∑ x,(w x:ℚ)^2)/Fintype.card X=μ*(μ+1-h) := by
    apply (Rat.cast_inj (α:=ℝ)).mp
    push_cast
    exact second
  obtain ⟨a,b⟩ := zero_sandwich w pos f s
  have eq : event_mean (fun x => w x=0)=
      ((((univ.filter (fun x => w x=0)).card:ℚ)/Fintype.card X:ℚ):ℝ) := by
    rw [event_card,count_filter]
    push_cast
    congr 3 <;> first | apply Finset.filter_congr_decidable | exact Subsingleton.elim _ _
  dsimp only
  rw [eq]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.zero_event_bounds
