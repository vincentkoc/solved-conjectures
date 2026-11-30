import Green51FiniteTilingMenus
import Green51OrderedCoverSamples
import Mathlib.Algebra.Group.Pi.Basic

/-! # Coordinate subgroups and full mixed sums -/

open scoped Pointwise

open Finset Function
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable (X : Type*) [AddGroup X] [DecidableEq X] [Fintype X]

noncomputable def coordinate_kernel {L : ℕ} (i : Fin L) : Finset (Fin L → X) :=
  univ.filter (fun x => x i=0)

noncomputable def coordinate_menu (L : ℕ) := univ.image (coordinate_kernel X : Fin L → Finset (Fin L → X))

theorem kernel_size {L : ℕ} (i : Fin L) :
    (coordinate_kernel X i).card=(Fintype.card X)^(L-1) := by
  simpa [coordinate_kernel] using Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset X) i (mem_univ (0:X))

theorem menu_size (L : ℕ) : (coordinate_menu X L).card≤L := by
  exact card_image_le.trans (by simp)

theorem coordinate_cover {L : ℕ} (B : Finset (Fin L → X)) (i : Fin L) :
    B+coordinate_kernel X i=univ ↔ ∀ x:X,∃ v∈B,v i=x := by
  constructor
  · intro eq x
    obtain ⟨u,hu,w,hw,sum⟩ := mem_add.mp (show (fun _ : Fin L => x)∈B+coordinate_kernel X i by rw [eq];exact mem_univ _)
    refine ⟨u,hu,?_⟩
    have at_i := congrFun sum i
    change u i+w i=x at at_i
    simpa [(mem_filter.mp hw).2] using at_i
  · intro hit
    apply eq_univ_of_forall
    intro y
    obtain ⟨v,hv,same⟩ := hit (y i)
    refine mem_add.mpr ⟨v,hv,-v+y,?_,by simp⟩
    exact mem_filter.mpr ⟨mem_univ _,by change -v i+y i=0;simp [same]⟩

theorem word_cover {b L : ℕ} (sz : Fintype.card X=b) (v : Fin b → Fin L → X) :
    sample_image v∈covers (coordinate_menu X L) b ↔ ∃ i,Surjective (fun j => v j i) := by
  constructor
  · intro h
    obtain ⟨_,A,mem,full⟩ := (mem_filter.mp h)
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    refine ⟨i,?_⟩
    intro x
    obtain ⟨y,hy,atx⟩ := (coordinate_cover X _ i).mp full x
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ⟨j,atx⟩
  · rintro ⟨i,hi⟩
    have dim : Fintype.card (Fin b)=Fintype.card X := by simp [sz]
    let e := Fintype.equivOfCardEq dim
    have inj := (Finite.injective_iff_surjective_of_equiv (f:=fun j => v j i) e).mpr hi
    have card := (image_card v).mpr (fun x y eq => inj (congrFun eq i))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,coordinate_kernel X i,
      mem_image_of_mem _ (mem_univ i),(coordinate_cover X _ i).mpr ?_⟩
    intro x
    obtain ⟨j,eq⟩ := hi x
    exact ⟨v j,mem_image_of_mem v (mem_univ _),eq⟩

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.coordinate_kernel
#print axioms Green51ExactTilingMenus.coordinate_menu
#print axioms Green51ExactTilingMenus.kernel_size
#print axioms Green51ExactTilingMenus.menu_size
#print axioms Green51ExactTilingMenus.coordinate_cover
#print axioms Green51ExactTilingMenus.word_cover
