import Green51TranslatedRootRows

/-! # The orbit of maximum roots and its exact cardinality -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem translated_root (B : Finset V) (g : ZMod 2 × V) :
    ({g}+slab {0} B)+({g}+slab {0} B)=modified B ∧ ({g}+slab {0} B).card=B.card+1 := by
  constructor
  · rw [add_add_add_comm,singleton_add_singleton,ZModModule.add_self]
    change 0+modified B=modified B
    rw [zero_add]
  · rw [card_singleton_add,singleton_root_size]

def largest_roots (B : Finset V) := univ.filter fun A : Finset (ZMod 2 × V) => A+A=modified B ∧ A.card=B.card+1

theorem largest_iff_translate {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    (A : Finset (ZMod 2 × V)) : A∈largest_roots B ↔ ∃ g : ZMod 2 × V, A={g}+slab {0} B := by
  simp only [largest_roots,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨root,size⟩
    exact singleton_parameter (root_rows B u hu only A root).1 ((maximum_iff_singleton hu only root).2.mp size)
  · rintro ⟨g,rfl⟩
    exact translated_root B g

theorem translation_injective (B : Finset V) (large : 1<B.card) :
    Function.Injective (fun g : ZMod 2 × V => {g}+slab {0} B) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ eq
  have h := congrArg (fun A => rows A a) eq
  change rows ({(a,x)}+slab {0} B) a=rows ({(b,y)}+slab {0} B) a at h
  rw [canonical_rows,canonical_rows,if_pos rfl] at h
  by_cases e : a=b
  · subst b
    rw [if_pos rfl] at h
    exact Prod.ext rfl (singleton_inj.mp h)
  · rw [if_neg e] at h
    have size := congrArg card h
    rw [card_singleton,card_singleton_add] at size
    omega

theorem largest_roots_card {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    (large : 1<B.card) : (largest_roots B).card=2*Fintype.card V := by
  have im : largest_roots B=univ.image (fun g : ZMod 2 × V => {g}+slab {0} B) := by
    ext A
    simp only [largest_iff_translate hu only,mem_image,mem_univ,true_and]
    exact exists_congr fun _ => eq_comm
  rw [im,card_image_of_injective _ (translation_injective B large),card_univ,Fintype.card_prod,ZMod.card]

theorem prime_all_roots {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    (prime : B.card.Prime) :
    (univ.filter fun A : Finset (ZMod 2 × V) => A+A=modified B)=largest_roots B := by
  ext A
  simp only [largest_roots,mem_filter,mem_univ,true_and]
  exact ⟨fun root => ⟨root,(maximum_iff_singleton hu only root).2.mpr (prime_singleton hu only prime root)⟩,And.left⟩

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.translated_root
#print axioms Green51OneHoleRoots.largest_roots
#print axioms Green51OneHoleRoots.largest_iff_translate
#print axioms Green51OneHoleRoots.translation_injective
#print axioms Green51OneHoleRoots.largest_roots_card
#print axioms Green51OneHoleRoots.prime_all_roots
