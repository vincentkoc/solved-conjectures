import Green51QuotaOmissionEvents

/-! # Binomial moments of a finite family counted over uniform outcomes -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical BigOperators
namespace Green51BalancedOmissions

theorem finite_mean_sum {X ι : Type*} [Fintype X] (S : Finset ι) (f : ι → X → ℝ) :
    finite_mean (fun x => ∑ i∈S,f i x)=∑ i∈S,finite_mean (f i) := by
  unfold finite_mean
  rw [sum_comm,sum_div]

theorem quota_event_mean {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ} (f : X → Fin L)
    (R : (X → Fin L) → Prop) :
    event_mean (fun w : quota_words f => R w.val)=quota_frequency f R := by
  classical
  unfold event_mean finite_mean quota_frequency
  rw [Fintype.card_coe]
  congr 1
  change ∑ w ∈ (quota_words f).attach,(if R w.val then (1:ℝ) else 0)=_
  rw [Finset.sum_attach (quota_words f) (fun w => if R w then (1:ℝ) else 0),←sum_filter]
  simp

theorem subset_moment {X ι : Type*} [Fintype X] [DecidableEq ι]
    (U : Finset ι) (D : X → Finset ι) (sub : ∀ x,D x⊆U) (r : ℕ) :
    finite_mean (fun x => ((D x).card.choose r:ℝ)) =
      ∑ J∈U.powersetCard r,event_mean (fun x => J⊆D x) := by
  classical
  have each (x : X) : ((D x).card.choose r:ℝ) =
      ∑ J∈U.powersetCard r,if J⊆D x then (1:ℝ) else 0 := by
    have eq' : (U.powersetCard r).filter (fun J => J⊆D x)=(D x).powersetCard r := by
      ext J
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (sub x),h.2⟩,h.1⟩⟩
    rw [←sum_filter,eq']
    simp
  simp_rw [each]
  rw [finite_mean_sum (U.powersetCard r) (fun J (x : X) => if J⊆D x then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro J _
  unfold event_mean
  congr 1
  funext x
  by_cases h : J⊆D x <;> simp [h]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.finite_mean_sum
#print axioms Green51BalancedOmissions.quota_event_mean
#print axioms Green51BalancedOmissions.subset_moment
