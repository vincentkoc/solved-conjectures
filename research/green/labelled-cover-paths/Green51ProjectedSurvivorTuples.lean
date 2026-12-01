import Green51DependentSurvivorEstimates

/-! # Dependent first coordinates in labelled product cells -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

variable {V J : Type*} [AddCommGroup V] [Module F V]

noncomputable def weakDraws (H : Finset V) (C : Finset J) (r : ℕ) : Finset (Fin r → V×J) :=
  (distinctDraws (H ×ˢ C) r).filter (fun x => tupleRank (Prod.fst ∘ x)<r)

theorem weak_draw_count (H : Finset V) (C : Finset J) (r : ℕ) :
    (weakDraws H C r).card ≤ (∑ d∈range r,patternCount r d*H.card^d)*C.card^r := by
  classical
  let E := (range r).biUnion (rankRows H r)
  let lift := fun p : (Fin r → V)×(Fin r → J) => fun i => (p.1 i,p.2 i)
  have sub : weakDraws H C r ⊆ (E ×ˢ Fintype.piFinset (fun _ : Fin r => C)).image lift := by
    intro x hx
    obtain ⟨inside,lt⟩ := mem_filter.mp hx
    obtain ⟨vals,inj⟩ := (distinct_draws_mem _ _).mp inside
    apply mem_image.mpr
    refine ⟨(Prod.fst ∘ x,Prod.snd ∘ x),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · apply mem_biUnion.mpr
      exact ⟨_,mem_range.mpr lt,(rank_row_mem _ _).mpr ⟨fun i => (mem_product.mp (vals i)).1,rfl⟩⟩
    · exact Fintype.mem_piFinset.mpr (fun i => (mem_product.mp (vals i)).2)
  have ecard : E.card≤∑ d∈range r,patternCount r d*H.card^d :=
    card_biUnion_le.trans (sum_le_sum (fun d _ => rank_row_count H r d))
  calc
    _ ≤ _ := (card_le_card sub).trans card_image_le
    _ = E.card*C.card^r := by simp [card_product,Fintype.card_piFinset]
    _ ≤ _ := Nat.mul_le_mul_right _ ecard

noncomputable def weakEvent (H : Finset V) (C : Finset J) (r : ℕ) (S : Finset (V×J)) : Prop :=
  ∃ x∈weakDraws H C r,tupleSet x ⊆ S

noncomputable def weakProjection (H : Finset V) (C : Finset J) (S : Finset (V×J)) : Prop :=
  ∃ r≤S.card,weakEvent H C r S

theorem projected_bernoulli [Fintype V] [Fintype J] (H : Finset V) (C : Finset J) (r n : ℕ) :
    Green51BalancedOmissions.event_mean (fun u => weakEvent H C r (coinSet (H ×ˢ C) n u)) ≤
      (∑ d∈range r,(patternCount r d:ℝ)*(H.card:ℝ)^d)*(C.card*rate n)^r := by
  classical
  apply (marked_union (weakDraws H C r) (fun x u => tupleSet x ⊆ coinSet (H ×ˢ C) n u)).trans
  calc
    _ = ∑ _∈weakDraws H C r,(rate n)^r := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (tuple_in_draw (mem_filter.mp hx).1)
      have eq := coin_inclusion _ (tupleSet x) sub n
      rw [sz] at eq
      exact (inclusion_fintype _ _ _ _).trans eq
    _ = ((weakDraws H C r).card:ℝ)*(rate n)^r := by simp
    _ ≤ ((∑ d∈range r,(patternCount r d:ℝ)*(H.card:ℝ)^d)*(C.card:ℝ)^r)*(rate n)^r := by
      apply mul_le_mul_of_nonneg_right _ (by unfold rate;positivity)
      exact_mod_cast weak_draw_count H C r
    _ = _ := by rw [mul_pow,mul_assoc]

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.weakDraws
#print axioms Green51LabelledCoverPaths.weak_draw_count
#print axioms Green51LabelledCoverPaths.weakEvent
#print axioms Green51LabelledCoverPaths.weakProjection
#print axioms Green51LabelledCoverPaths.projected_bernoulli
