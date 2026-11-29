import Green51OneHoleCosetDimension
import Green51HalfSizeExceptions
import Green51UniqueDirectionSlice

/-! # Many sumsets with a quarter-size root and codimension-two largest flat -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51DirectionProfiles Green51HyperplaneRoots Green51FibreGraphs Green51LocalFlats Finset Module
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [Module.Finite F V]

noncomputable def dimensionFamily (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Module.Finite F V] (k d : ℕ) : Finset (Finset (F×V)) :=
  univ.filter fun T => (∃ A : Finset (F×V), A.card=k+1 ∧ A+A=T) ∧
    maxCosetDim F (F×V) (T : Set (F×V))=d+1

theorem singleton_root_size (B : Finset V) : (slab {0} B).card=B.card+1 := by
  rw [slab,pack_card]
  have bits : (univ : Finset F)={0,1} := by decide
  simp [bits,zero_ne_one,one_ne_zero,Nat.add_comm]

theorem unique_to_dimension (d k : ℕ) (hd : finrank F V=d+2) (large : 2<Fintype.card V)
    (pos : 0<k) : (uniqueRows V k).card ≤ (dimensionFamily V k d).card := by
  have inc : (uniqueRows V k).image modified ⊆ dimensionFamily V k d := by
    rintro T h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨sz,u,hu,only⟩ := unique_rows_data pos (by omega) B hB
    refine mem_filter.mpr ⟨mem_univ _,⟨slab {0} B,?_,rfl⟩,one_hole_dimension d hd large B u hu only⟩
    rw [singleton_root_size,sz]
  simpa only [card_image_of_injective _ modified_injective] using card_le_card inc

theorem many_quarter_roots (d q : ℕ) (hd : finrank F V=d+2) (order : Fintype.card V=8*q) :
    (8*q-1)*2^(4*q) ≤ (dimensionFamily V (4*q) d).card +
      2*((8*q-1).choose 2 * 2^(2*q)) := by
  have ordPos : 0<Fintype.card V := Fintype.card_pos
  have lb := unique_incidence q (4*q) order
  rw [(upper_coefficients q).1] at lb
  simp only [Nat.choose_self,mul_one] at lb
  exact lb.trans (Nat.add_le_add_right (unique_to_dimension d (4*q) hd (by omega) (by omega)) _)

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.dimensionFamily
#print axioms Green51BoundaryPairs.singleton_root_size
#print axioms Green51BoundaryPairs.unique_to_dimension
#print axioms Green51BoundaryPairs.many_quarter_roots
