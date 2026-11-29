import Green51SlopeMultiplicityTails

/-! # Changing coordinates and indexing in a representation profile -/

open Finset
open scoped Classical
namespace Green51SlopeFibres

variable {I J G H : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

theorem mass_transport (e : J ≃ I) (E : G ≃+ H) (f : I → G) (w : G) :
    mass (fun j => E (f (e j))) (E w)=mass f w := by
  let term (i j : I) : ℕ := if i≠j ∧ f i+f j=w then 1 else 0
  change (∑ i : J, ∑ j : J, if i≠j ∧ E (f (e i))+E (f (e j))=E w then 1 else 0)=_
  calc
    _ = ∑ i:J, ∑ j:J,term (e i) (e j) := by simp only [term,←map_add,E.injective.eq_iff,e.injective.ne_iff]
    _ = ∑ i:J, ∑ j:I,term (e i) j := sum_congr rfl (fun i _ => e.sum_comp (term (e i)))
    _ = _ := e.sum_comp (fun i => ∑ j:I,term i j)

variable [Fintype G] [Fintype H]

theorem tail_transport (e : J ≃ I) (E : G ≃+ H) (f : I → G) (h : ℕ) :
    (tail (fun j => E (f (e j))) h).card=(tail f h).card := by
  have eq : tail (fun j => E (f (e j))) h=(tail f h).image E := by
    ext z
    obtain ⟨w,rfl⟩ := E.surjective z
    simp [tail,mass_transport]
  rw [eq,card_image_of_injective _ E.injective]

def excessEnergy {A V : Type*} [Fintype A] [DecidableEq A] [Add V] [Fintype V] [DecidableEq V]
    (f : A → V) : ℕ := ∑ w, (mass f w-2)^2

theorem energy_transport (e : J ≃ I) (E : G ≃+ H) (f : I → G) :
    excessEnergy (fun j => E (f (e j))) = excessEnergy f := by
  rw [excessEnergy,←E.toEquiv.sum_comp]
  simp [excessEnergy,mass_transport]
end Green51SlopeFibres
#print axioms Green51SlopeFibres.tail_transport
#print axioms Green51SlopeFibres.energy_transport
