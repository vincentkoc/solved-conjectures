import Green51PuncturedSliceComparison
import Green51EventSliceProjection

/-! # Ordered samples with marks depending on the number drawn -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51ConditionalPlaneRanks
open scoped Classical

noncomputable def trialProb (d k : ℕ) (P : Finset (Cube d) → Prop) : ℝ :=
  ((univ.filter (fun a : Fin k → Cube d => P (univ.image a))).card:ℝ)/((2:ℝ)^d)^k

theorem punctured_trials (d k : ℕ) (P : Finset (Cube d) → Prop) (cap : k≤((univ : Finset (Cube d)).erase 0).card) :
    |slice ((univ : Finset (Cube d)).erase 0) k P-trialProb d k P|≤(k:ℝ)^2/(2:ℝ)^d := by
  let T := (univ : Finset (Cube d)).erase 0
  have h := ordering_gap T k cap P
  have cardN : T.card+1=2^d := by
    dsimp [T]
    rw [card_erase_add_one (mem_univ _)]
    simp [Cube,Fintype.card_fun,ZMod.card]
  have pop : (T.card:ℝ)+1=(2:ℝ)^d := by exact_mod_cast cardN
  have pop' : (Fintype.card (Cube d):ℝ)=(2:ℝ)^d := by simp [Cube,Fintype.card_fun,ZMod.card]
  change |_ - _|≤_ at h
  rw [pop',card_powersetCard] at h
  have loss := clean_loss cap
  rw [show ((T.card+1:ℕ):ℝ)=(2:ℝ)^d by exact_mod_cast cardN,pop] at loss
  refine Eq.trans_le ?_ (h.trans loss)
  simp only [Green51ConditionalPlaneRanks.slice,card_powersetCard,trialProb,support,T]
  apply congrArg abs
  apply congrArg₂ (fun a b : ℝ => a-b)
  all_goals apply congrArg₂ (fun a b : ℝ => a/b)
  all_goals first | rfl | (apply congrArg (Nat.cast : ℕ → ℝ); apply congrArg Finset.card; ext x; simp)

theorem cardinal_slice {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (k : ℕ)
    (P : ℕ → Finset V → Prop) :
    Green51ConditionalPlaneRanks.slice T k (fun D => P D.card D)=Green51ConditionalPlaneRanks.slice T k (P k) := by
  unfold Green51ConditionalPlaneRanks.slice
  congr 2
  apply congrArg Finset.card
  ext D
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,eqn⟩,h⟩
    exact ⟨⟨sub,eqn⟩,eqn ▸ h⟩
  · rintro ⟨⟨sub,eqn⟩,h⟩
    exact ⟨⟨sub,eqn⟩,eqn.symm ▸ h⟩

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.punctured_trials
#print axioms Green51FlatMultiplicityLaw.cardinal_slice
