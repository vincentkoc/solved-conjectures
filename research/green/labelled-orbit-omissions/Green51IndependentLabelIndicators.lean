import Green51FiniteSubsetVariation
import Green51UniformEmbeddingTransfer

/-! # Inclusion probabilities of independent labels -/

open scoped Pointwise

open Finset Green51BalancedOmissions Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α B : Type*}

noncomputable def independentSet (D : Finset α) (a : B) (u : α → B) : Finset α :=
  D.filter (fun p => u p=a)

theorem independent_subset (D : Finset α) (a : B) (u : α → B) :
    independentSet D a u ⊆ D := filter_subset _ _

theorem independent_contains {D R : Finset α} (sub : R ⊆ D) (a : B) (u : α → B) :
    R ⊆ independentSet D a u ↔ ∀ p∈R,u p=a := by
  classical
  exact ⟨fun h p hp => (mem_filter.mp (h hp)).2,
    fun h p hp => mem_filter.mpr ⟨sub hp,h p hp⟩⟩

theorem independent_inclusion [Fintype α] [Fintype B] (D R : Finset α) (sub : R⊆D) (a : B) :
    inclusion (independentSet D a) R = (1/(Fintype.card B:ℝ))^R.card := by
  classical
  letI : Nonempty B := ⟨a⟩
  let opts := fun p : α => if p∈R then ({a}:Finset B) else univ
  have eqv : sampleCount (fun u : α → B => R ⊆ independentSet D a u)=(Fintype.piFinset opts).card := by
    rw [count_filter]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,mem_univ,true_and,independent_contains sub,Fintype.mem_piFinset]
    constructor
    · intro h p
      by_cases hp : p∈R
      · simpa [opts,hp] using h p hp
      · simp [opts,hp]
    · intro h p hp
      simpa [opts,hp] using h p
  have den : (Fintype.card (α → B):ℝ)=∏ _ : α,(Fintype.card B:ℝ) := by simp [Fintype.card_fun]
  have count : (Fintype.card B:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inclusion,event_card,eqv,Fintype.card_piFinset,Nat.cast_prod,den,←prod_div_distrib]
  calc
    _ = ∏ p : α,if p∈R then (1/(Fintype.card B:ℝ)) else 1 := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p∈R <;> simp [opts,hp,count]
    _ = _ := by rw [Fintype.prod_ite_mem];simp

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.independentSet
#print axioms Green51LabelledOmissions.independent_subset
#print axioms Green51LabelledOmissions.independent_contains
#print axioms Green51LabelledOmissions.independent_inclusion
