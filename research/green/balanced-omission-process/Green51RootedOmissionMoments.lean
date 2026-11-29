import Green51FiniteIncidenceMoments

/-! # Binomial moments conditional on a prescribed set of omissions -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators
namespace Green51BalancedOmissions
variable {X ι : Type*} [Fintype X] [DecidableEq ι]

noncomputable def rooted_moment (U S : Finset ι) (D : X → Finset ι) (j : ℕ) : ℝ :=
  ∑ J∈(U\S).powersetCard j,event_mean (fun x => S∪J⊆D x)

theorem rooted_moment_by_row (U S : Finset ι) (D : X → Finset ι) (valid : ∀ x,D x⊆U) (j : ℕ) :
    rooted_moment U S D j=finite_mean (fun x => if S⊆D x then ((D x\S).card.choose j:ℝ) else 0) := by
  classical
  unfold rooted_moment
  have each (x : X) :
      (∑ J∈(U\S).powersetCard j,if S∪J⊆D x then (1:ℝ) else 0)=
      (if S⊆D x then ((D x\S).card.choose j:ℝ) else 0) := by
    by_cases sx : S⊆D x
    · rw [if_pos sx,←sum_filter]
      have eq' : (((U\S).powersetCard j).filter (fun J => S∪J⊆D x))=(D x\S).powersetCard j := by
        ext J
        simp only [mem_filter,mem_powersetCard,union_subset_iff]
        constructor
        · rintro ⟨⟨ju,sz⟩,_,jd⟩
          exact ⟨fun i hi => mem_sdiff.mpr ⟨jd hi,(mem_sdiff.mp (ju hi)).2⟩,sz⟩
        · rintro ⟨jd,sz⟩
          exact ⟨⟨fun i hi => mem_sdiff.mpr ⟨valid x (mem_sdiff.mp (jd hi)).1,(mem_sdiff.mp (jd hi)).2⟩,sz⟩,
            sx,fun i hi => (mem_sdiff.mp (jd hi)).1⟩
      rw [eq']
      simp
    · simp [union_subset_iff,sx]
  rw [←show finite_mean (fun x => ∑ J∈(U\S).powersetCard j,if S∪J⊆D x then (1:ℝ) else 0) =
      finite_mean (fun x => if S⊆D x then ((D x\S).card.choose j:ℝ) else 0) by simp_rw [each]]
  rw [finite_mean_sum]
  apply sum_congr rfl
  intro J _
  unfold event_mean
  congr 1
  funext x
  by_cases h : S∪J⊆D x <;> simp [h]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.rooted_moment
#print axioms Green51BalancedOmissions.rooted_moment_by_row
