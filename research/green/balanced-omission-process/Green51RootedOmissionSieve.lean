import Green51RootedOmissionMoments
import Green51UniformPoissonInversion

/-! # Alternating bounds for the probability of one entire omission configuration -/

open scoped Pointwise

open Finset Green51PoissonRows
open scoped Classical BigOperators
namespace Green51BalancedOmissions
variable {X ι : Type*} [Fintype X] [DecidableEq ι]

noncomputable def rooted_partial (U S : Finset ι) (D : X → Finset ι) (k : ℕ) :=
  ∑ j∈range (k+1),(-1:ℝ)^j*rooted_moment U S D j

theorem exact_set_brackets (U S : Finset ι) (D : X → Finset ι) (valid : ∀ x,D x⊆U) (k : ℕ) :
    rooted_partial U S D (2*k+1) ≤ event_mean (fun x => D x=S) ∧
    event_mean (fun x => D x=S) ≤ rooted_partial U S D (2*k) := by
  classical
  have exchange (k : ℕ) : rooted_partial U S D k =
      finite_mean (fun x => ∑ j∈range (k+1),(-1:ℝ)^j*
        (if S⊆D x then ((D x\S).card.choose j:ℝ) else 0)) := by
    unfold rooted_partial
    rw [finite_mean_sum]
    simp_rw [finite_mean_mul,rooted_moment_by_row U S D valid]
  have both (x : X) :
      (∑ j∈range (2*k+1+1),(-1:ℝ)^j*(if S⊆D x then ((D x\S).card.choose j:ℝ) else 0)) ≤
        (if D x=S then (1:ℝ) else 0) ∧
      (if D x=S then (1:ℝ) else 0) ≤
        ∑ j∈range (2*k+1),(-1:ℝ)^j*(if S⊆D x then ((D x\S).card.choose j:ℝ) else 0) := by
    by_cases sx : S⊆D x
    · have eq' : (D x\S).card=0 ↔ D x=S := by
        rw [card_eq_zero,sdiff_eq_empty_iff_subset]
        exact ⟨fun ds => Subset.antisymm ds sx,fun h => h ▸ Subset.rfl⟩
      simpa only [sx,if_true,sieveTerm,zero_add,Nat.choose_zero_right,Nat.cast_one,mul_one,eq',add_assoc] using
        row_bracket (D x\S).card 0 k
    · have ne : D x≠S := fun h => sx (h ▸ Subset.rfl)
      simp [sx,ne]
  rw [exchange,exchange]
  unfold event_mean
  constructor
  · apply finite_mean_mono
    intro x
    by_cases h : D x=S <;> simpa only [h,if_pos,if_neg] using (both x).1
  · apply finite_mean_mono
    intro x
    by_cases h : D x=S <;> simpa only [h,if_pos,if_neg] using (both x).2

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.rooted_partial
#print axioms Green51BalancedOmissions.exact_set_brackets
