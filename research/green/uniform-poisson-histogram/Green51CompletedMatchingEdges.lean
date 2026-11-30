import Green51UniformSliceSpectrum
import Green51GraphDirectionPairs

/-! # Complete pairs in one nonzero direction of a uniformly sampled binary cube -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51UniformSliceSpectrum
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
variable {I : Type*} [Fintype I] {n : ℕ}

noncomputable def completed (e : (I×Bool)≃Cube n) (A : Finset (Cube n)) : Finset I :=
  univ.filter fun i => e (i,false)∈A ∧ e (i,true)∈A

noncomputable def ends (e : (I×Bool)≃Cube n) (T : Finset I) : Finset (Cube n) :=
  (T ×ˢ (univ : Finset Bool)).map e.toEmbedding

theorem ends_card (e : (I×Bool)≃Cube n) (T : Finset I) : (ends e T).card=2*T.card := by
  simp [ends,mul_comm]

theorem chosen_ends (e : (I×Bool)≃Cube n) (T : Finset I) (A : Finset (Cube n)) :
    T⊆completed e A ↔ ends e T⊆A := by
  constructor
  · intro sub x hx
    obtain ⟨⟨i,b⟩,hm,rfl⟩ := mem_map.mp hx
    obtain ⟨lo,hi⟩ := (mem_filter.mp (sub (mem_product.mp hm).1)).2
    cases b <;> assumption
  · intro sub i hi
    have both (b : Bool) : e (i,b)∈A := sub (mem_map.mpr ⟨(i,b),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩)
    exact mem_filter.mpr ⟨mem_univ _,both false,both true⟩

theorem representatives_twice (e : (I×Bool)≃Cube n) (a : Cube n)
    (step : ∀ i, e (i,true)=e (i,false)+a) (A : Finset (Cube n)) :
    (representatives A a).card=2*(completed e A).card := by
  have toggle (i : I) (b : Bool) : a+e (i,b)=e (i,!b) := by
    cases b
    · simpa [add_comm] using (step i).symm
    · rw [Bool.not_true,step,add_left_comm a _ a,ZModModule.add_self,add_zero]
  have eq : representatives A a=ends e (completed e A) := by
    ext x
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    simp only [representatives,mem_filter,ends,mem_map_equiv,Equiv.symm_apply_apply,
      mem_product,completed,mem_univ,true_and,and_true,toggle]
    cases b <;> simp [and_comm]
  rw [eq,ends_card]

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.completed
#print axioms Green51SlicePoissonHistogram.ends
#print axioms Green51SlicePoissonHistogram.ends_card
#print axioms Green51SlicePoissonHistogram.chosen_ends
#print axioms Green51SlicePoissonHistogram.representatives_twice
