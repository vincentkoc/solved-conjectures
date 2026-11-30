import Green51SimplePatternInsertion
import Green51PhysicalSumsetEdges

/-! # Colored graph constraints from cut estimates on ordinary representation counts -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

def choose_event (take : Bool) (p : Prop) : Prop := if take then p else ¬p

def choose_prob (take : Bool) (q : ℝ) : ℝ := if take then q else 1-q

theorem choose_unit (take : Bool) {q : ℝ} (lo : 0≤q) (hi : q≤1) :
    0≤choose_prob take q ∧ choose_prob take q≤1 := by cases take <;> simp [choose_prob] <;> constructor <;> linarith

noncomputable def chosen_relation {n : ℕ} (A : Finset (Cube n)) (take : Bool) (J : Finset ℕ)
    (x y : Cube n) : Prop := choose_event take (mark A (x+y)∈J)

noncomputable def chosen_prob (lam : ℝ) (take : Bool) (J : Finset ℕ) : ℝ :=
  choose_prob take (∑ j∈J,poisson_mass lam j)

theorem selected_sum {n : ℕ} (A U V : Finset (Cube n)) (take : Bool) (J : Finset ℕ) :
    (∑ x∈U,∑ y∈V,relation_weight (chosen_relation A take J) x y)/((2:ℝ)^n)^2=
      if take then rect_event A U V J else area U V-rect_event A U V J := by
  classical
  cases take with
  | true => simp [relation_weight,chosen_relation,choose_event,rect_event]
  | false =>
    have eq (x y : Cube n) : relation_weight (chosen_relation A false J) x y=
        1-(if mark A (x+y)∈J then (1:ℝ) else 0) := by
      by_cases h : mark A (x+y)∈J <;> simp [relation_weight,chosen_relation,choose_event,h]
    simp_rw [eq,sum_sub_distrib]
    simp [area,rect_event,sub_div]

theorem scale_cut {a b p ε N : ℝ} (np : 0<N) (bound : |a/N-(b/N)*p|≤ε) :
    |a-b*p|≤ε*N := by
  rw [show a/N-(b/N)*p=(a-b*p)/N by ring,abs_div,abs_of_pos np,div_le_iff₀ np] at bound
  exact bound

theorem signed_cut {n s : ℕ} {lam δ : ℝ} (A U V : Finset (Cube n)) (mem : A∈Ω n s)
    (good : A∉cut_failures n s lam δ) (take : Bool) (J : Finset ℕ) :
    |(∑ x∈U,∑ y∈V,relation_weight (chosen_relation A take J) x y)-
      (U.card:ℝ)*V.card*chosen_prob lam take J|≤δ*(Fintype.card (Cube n):ℝ)^2 := by
  have base : |rect_event A U V J-area U V*(∑ j∈J,poisson_mass lam j)|≤δ :=
    (lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem,U,V,J,h⟩))).le
  rw [show (Fintype.card (Cube n):ℝ)=(2:ℝ)^n by simp [Cube]]
  apply scale_cut (by positivity)
  rw [selected_sum]
  change |(if take then _ else _)-area U V*chosen_prob lam take J|≤δ
  cases take with
  | true => simpa [chosen_prob,choose_prob] using base
  | false =>
    simp only [Bool.false_eq_true,if_false,chosen_prob,choose_prob]
    rw [show area U V-rect_event A U V J-area U V*(1-∑ j∈J,poisson_mass lam j)=
      -(rect_event A U V J-area U V*(∑ j∈J,poisson_mass lam j)) by ring,abs_neg]
    exact base

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.choose_event
#print axioms Green51PoissonPatternCounts.choose_prob
#print axioms Green51PoissonPatternCounts.choose_unit
#print axioms Green51PoissonPatternCounts.chosen_relation
#print axioms Green51PoissonPatternCounts.chosen_prob
#print axioms Green51PoissonPatternCounts.selected_sum
#print axioms Green51PoissonPatternCounts.scale_cut
#print axioms Green51PoissonPatternCounts.signed_cut
