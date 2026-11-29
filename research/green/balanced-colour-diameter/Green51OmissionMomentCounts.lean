import Green51PrescribedOmissions
import Green51FiniteIncidenceMoments

/-! # Intersection probabilities and binomial moments of the missing pair count -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise BigOperators
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V] {L : ℕ}

noncomputable def quota_moment (f : V → Fin L) (r : ℕ) : ℝ :=
  finite_mean (fun w : quota_words f => ((missing_pairs w.val).card.choose r:ℝ))

theorem moment_by_subsets (f : V → Fin L) (r : ℕ) :
    quota_moment f r=∑ J∈(pair_space V L).powersetCard r,quota_frequency f (fun w => J⊆missing_pairs w) := by
  have sub (w : quota_words f) : missing_pairs w.val ⊆ pair_space V L := filter_subset ..
  unfold quota_moment
  rw [subset_moment (pair_space V L) _ sub r]
  exact sum_congr rfl (fun J _ => quota_event_mean f (fun w => J⊆missing_pairs w))

theorem finite_moment_bounds (f : V → Fin L) (K r : ℕ) (kp : 1 ≤ K)
    (size : ∀ i,K ≤ (word_cell f i).card ∧ (word_cell f i).card ≤ K+1)
    (scale : 2*(3*r+1)*(K+1) ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let a := (K:ℝ)^2/(2*N)
    let E := (r:ℝ)*balanced_error N K r
    let M : ℝ := (pair_space V L).card.choose r
    M*exp (-(r:ℝ)*a-E) ≤ quota_moment f r ∧ quota_moment f r ≤ M*exp (-(r:ℝ)*a+E) := by
  intro N a E M
  let U := (pair_space V L).powersetCard r
  have one (J : Finset (Fin L × V)) (hj : J∈U) :
      exp (-(r:ℝ)*a-E) ≤ quota_frequency f (fun w => J⊆missing_pairs w) ∧
      quota_frequency f (fun w => J⊆missing_pairs w) ≤ exp (-(r:ℝ)*a+E) := by
    obtain ⟨valid,sz⟩ := mem_powersetCard.mp hj
    have b := quota_missing_bounds f K kp size J valid (sz ▸ scale)
    simpa only [sz] using b
  rw [moment_by_subsets]
  have low := sum_le_sum (s:=U) (fun J h => (one J h).1)
  have high := sum_le_sum (s:=U) (fun J h => (one J h).2)
  simpa only [sum_const,nsmul_eq_mul,U,card_powersetCard] using And.intro low high

theorem pair_space_card : (pair_space V L).card = L*(Fintype.card V-1) := by
  simp [pair_space,card_erase_of_mem]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.quota_moment
#print axioms Green51BalancedOmissions.moment_by_subsets
#print axioms Green51BalancedOmissions.finite_moment_bounds
#print axioms Green51BalancedOmissions.pair_space_card
