import Green51IncidenceHistogramMeans
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Representation counts of a sum with a prescribed finite set -/

open scoped Pointwise

open Finset
namespace Green51CrossSumProfiles
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

def translate_row (A : Finset G) (z : G) := A.image (fun x => z-x)

theorem translate_size (A : Finset G) (z : G) : (translate_row A z).card=A.card := by
  apply card_image_of_injective
  intro x y h
  have eq : -x= -y := add_left_cancel (show z+(-x)=z+(-y) by simpa [sub_eq_add_neg] using h)
  exact neg_injective eq

theorem translate_column (A : Finset G) (x : G) :
    column univ (translate_row A) x=A.image (fun a => x+a) := by
  ext z
  simp only [column,mem_filter,mem_univ,true_and,translate_row,mem_image]
  constructor
  · rintro ⟨a,ha,eq⟩
    exact ⟨a,ha,(sub_eq_iff_eq_add.mp eq).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,by simp⟩

theorem row_nonempty (A B : Finset G) (z : G) : (B∩translate_row A z).Nonempty ↔ z∈B+A := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨bx,hx⟩ := mem_inter.mp h
    obtain ⟨a,ha,eq⟩ := mem_image.mp hx
    exact mem_add.mpr ⟨x,bx,a,ha,(sub_eq_iff_eq_add.mp eq).symm⟩
  · rintro zmem
    obtain ⟨x,hx,a,ha,rfl⟩ := mem_add.mp zmem
    exact ⟨x,mem_inter.mpr ⟨hx,mem_image.mpr ⟨a,ha,by simp⟩⟩⟩

theorem sumset_fraction (A B : Finset G) :
    fraction univ (translate_row A) B 0=1-((B+A).card:ℝ)/Fintype.card G := by
  classical
  have eq : rows univ (translate_row A) B 0=(B+A)ᶜ := by
    ext z
    rw [mem_compl,row_nonempty A B z |>.not.symm]
    simp [rows,←card_pos]
  have np : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp only [fraction,statistic,eq,card_compl,card_univ]
  rw [Nat.cast_sub (card_le_univ _),sub_div,div_self (ne_of_gt np)]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.translate_row
#print axioms Green51CrossSumProfiles.translate_size
#print axioms Green51CrossSumProfiles.translate_column
#print axioms Green51CrossSumProfiles.row_nonempty
#print axioms Green51CrossSumProfiles.sumset_fraction
