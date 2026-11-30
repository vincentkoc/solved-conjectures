import Green51PhysicalPopularRows
import Green51RepeatedOutputBins
import Green51CosetFunctionSamples

/-! # Marking a common output supplies distinct ordered graph representations -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats
namespace Green51PopularGraphDimensions
open scoped Classical Pointwise
variable {R J I : Type*} [Fintype R] [Fintype I] [Fintype J] {x y : ℕ}

theorem paired_multiplicity {a : Cube x} (e : (R×Bool)≃Cube x) (step : ∀ i, e (i,true)=e (i,false)+a)
    (f : Cube x→Cube y) (u : Cube y) :
    (graph_reps f a u).card=2*(univ.filter fun i => (paired_words e f).2 i=u).card := by
  classical
  let S := univ.filter fun i => (paired_words e f).2 i=u
  have eq : (S×ˢ(univ:Finset Bool)).map e.toEmbedding=graph_reps f a u := by
    ext v
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective v
    rw [mem_map_equiv]
    simp only [Equiv.symm_apply_apply,mem_product,mem_univ,and_true,graph_reps,mem_filter,true_and,S]
    change f (e (i,false))+f (e (i,true))=u ↔ f (e (i,b))+f (e (i,b)+a)=u
    cases b
    · rw [step]
    · rw [step,add_assoc,ZModModule.add_self,add_zero,add_comm]
  rw [←eq,card_map,card_product]
  simp [S,Nat.mul_comm]

noncomputable def mark_words (e : (R×Bool)≃Cube x) (z : (J×I)≃R) :
    (Cube x→Cube y)≃((R→Cube y)×(J→I→Cube y)) :=
  (paired_words e).trans (Equiv.prodCongr (Equiv.refl _) (restrict_cube z))

theorem mark_multiplicity {a : Cube x} (e : (R×Bool)≃Cube x) (step : ∀ i, e (i,true)=e (i,false)+a)
    (z : (J×I)≃R) (f : Cube x→Cube y) {u : Cube y} (mark : u∈common_bins ((mark_words e z f).2)) :
    2*Fintype.card J≤(graph_reps f a u).card := by
  classical
  have each : ∀ j : J, ∃ i : I, (paired_words e f).2 (z (j,i))=u := by
    intro j
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp mark).2 j)
    exact ⟨i,hi⟩
  choose pick val using each
  let F := fun j => z (j,pick j)
  have inj : Function.Injective F := fun _ _ h => congrArg Prod.fst (z.injective h)
  have sub : univ.image F ⊆ univ.filter fun r => (paired_words e f).2 r=u := by
    intro w hw;obtain ⟨j,_,rfl⟩ := mem_image.mp hw;exact mem_filter.mpr ⟨mem_univ _,val j⟩
  rw [paired_multiplicity e step]
  exact Nat.mul_le_mul_left _ (by simpa only [card_image_of_injective _ inj,card_univ] using card_le_card sub)

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.paired_multiplicity
#print axioms Green51PopularGraphDimensions.mark_words
#print axioms Green51PopularGraphDimensions.mark_multiplicity
