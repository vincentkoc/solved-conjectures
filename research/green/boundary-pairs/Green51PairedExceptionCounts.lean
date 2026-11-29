import Green51NearHyperplaneSums
import Green51TypicalSingleDirection

/-! # Pairing exceptional sets across a single deletion -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Green51HyperplaneForms Green51HyperplaneRoots Green51FibreGraphs Green51HyperplaneAsymptotic
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

def modified (B : Finset V) := slab {0} B + slab {0} B

theorem modified_injective : Function.Injective (modified (V:=V)) := by
  intro B D eq
  have h := congrArg (fun T => rows T 1) eq
  simpa [modified,split_square,slab_rows] using h

theorem outer_card (B : Finset V) :
    (off (LinearMap.fst F F V) (modified B)).card=B.card := by
  let j : V ↪ F × V := ⟨fun v => (1,v),fun _ _ eq => congrArg Prod.snd eq⟩
  have jeq (w : V) : j w=(1,w) := rfl
  have set : off (LinearMap.fst F F V) (modified B) = B.map j := by
    rw [show modified B=slab (insert 0 (B+B)) B from split_square B]
    ext ⟨a,x⟩
    rcases bit a with rfl|rfl <;> simp [mem_off,mem_map,jeq,slab,pack_mem]
  rw [set,card_map]

theorem matched (B : Finset V) (good : B∈goodRows V) :
    ∃ u : V, u≠0 ∧ (slab univ B).erase (0,u)=modified B ∧
      modified B∈near (LinearMap.fst F F V) := by
  obtain ⟨bad,one,thin⟩ := mem_filter.mp good
  obtain ⟨u,hu,only⟩ := sole_missing B bad one
  have erase : (slab univ B).erase (0,u)=modified B := remove_missing B u hu only
  refine ⟨u,hu,erase,mem_filter.mpr ⟨mem_univ _,⟨slab {0} B,rfl⟩,?_,?_⟩⟩
  · have set : plane (LinearMap.fst F F V) \ modified B = {(0,u)} := by
      ext ⟨a,x⟩
      rcases bit a with rfl|rfl <;> simp [←erase,mem_plane,slab,pack_mem,LinearMap.fst_apply]
    rw [set,card_singleton]
  · rw [outer_card,Fintype.card_prod,show Fintype.card F=2 by decide]
    omega

theorem measured_pairs :
    (2*Fintype.card V-1)*(goodRows V).card ≤ (outside (F × V)).card := by
  have pos : (LinearMap.fst F F V)≠0 := by
    intro eq
    exact one_ne_zero (show (1:F)=0 from DFunLike.congr_fun eq ((1:F),(0:V)))
  have inc : (goodRows V).image modified ⊆ near (LinearMap.fst F F V) := by
    intro T h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,_,yes⟩ := matched B hb
    exact yes
  have n := card_le_card inc
  rw [card_image_of_injective _ modified_injective] at n
  have all := near_total _ pos
  rw [Fintype.card_prod,show Fintype.card F=2 by decide] at all
  exact (Nat.mul_le_mul_left _ n).trans all

theorem compare_sides (q : ℕ) (sz : Fintype.card V=8*q) :
    (among (allForms (F × V))).card ≤ (outside (F × V)).card +
      (16*q-1)*((8*q-1).choose 2 * 7^(2*q) + (8*q-1)*((4*q+1)*2^(4*q))) := by
  have h₁ := all_hyperplanes (V:=V)
  have h₂ := measured_pairs (V:=V)
  have byForm : 2*Fintype.card V-1=16*q-1 := by omega
  rw [byForm,pattern_card] at h₁
  rw [byForm] at h₂
  calc
    _ ≤ (16*q-1)*(badPatterns V).card := (Nat.le_add_right _ _).trans_eq h₁
    _ ≤ _ := (Nat.mul_le_mul_left (16*q-1) (clean_mass q sz)).trans (by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (16*q-1) ((8*q-1).choose 2*7^(2*q))]
      omega)

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.modified
#print axioms Green51BoundaryPairs.modified_injective
#print axioms Green51BoundaryPairs.outer_card
#print axioms Green51BoundaryPairs.matched
#print axioms Green51BoundaryPairs.measured_pairs
#print axioms Green51BoundaryPairs.compare_sides
