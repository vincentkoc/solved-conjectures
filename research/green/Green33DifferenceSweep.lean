import Mathlib

/-! A translate of a finite set introduces only its boundary into
the union of consecutive translates in a fixed direction. -/
namespace Green33DifferenceMixing
open Finset
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G]

def segment (d:G) (L:ℕ):Finset G := (range L).image (fun j=>j • d)

def boundary (X:Finset G) (d:G):ℕ:=((d +ᵥ X)\X).card

def sweep (X:Finset G) (d:G) (L:ℕ):Finset G:=
  (range (L+1)).biUnion (fun j=>(j • d) +ᵥ X)

theorem segment_card (d:G) (L:ℕ) (short:L≤addOrderOf d) : (segment d L).card=L := by
  rw [segment,card_image_of_injOn,card_range]
  intro i hi j hj eq
  exact nsmul_injOn_Iio_addOrderOf (lt_of_lt_of_le (mem_range.mp hi) short)
    (lt_of_lt_of_le (mem_range.mp hj) short) eq

theorem sweep_card (X:Finset G) (d:G) (L:ℕ) :
    (sweep X d L).card≤X.card+L*boundary X d := by
  induction L with
  | zero => simp [sweep]
  | succ L ih =>
    let U:=sweep X d L
    let Y:Finset G:=((L+1) • d) +ᵥ X
    have old:(L • d) +ᵥ X⊆U:=by
      intro x hx;exact mem_biUnion.mpr ⟨L,mem_range.mpr (by omega),hx⟩
    have next:sweep X d (L+1)=Y∪U:=by
      simp only [sweep,Y,U,range_add_one,biUnion_insert]
    have sub:Y\U⊆Y\((L • d) +ᵥ X):=by
      intro u hu
      obtain ⟨hY,hU⟩:=mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hY,fun h=>hU (old h)⟩
    have card:(Y\((L • d) +ᵥ X)).card=boundary X d:=by
      dsimp only [Y,boundary]
      rw [succ_nsmul,add_vadd,←vadd_finset_sdiff,card_vadd_finset]
    have step:=card_le_card sub
    rw [card] at step
    rw [next,←card_sdiff_add_card]
    change (Y\U).card+U.card≤_
    change U.card≤_ at ih
    rw [Nat.succ_mul];omega

/-- A difference of two segment points, translated by L steps,
is an unsigned shift of at most 2L steps. -/
theorem segment_difference_cover (X:Finset G) (d:G) (L:ℕ) :
    (L • d) +ᵥ (X+(segment d (L+1)-segment d (L+1))) ⊆sweep X d (2*L) := by
  intro y hy
  obtain ⟨w,hw,rfl⟩:=mem_vadd_finset.mp hy
  obtain ⟨x,hx,z,hz,rfl⟩:=mem_add.mp hw
  obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hz
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
  have small:=mem_range.mp hi
  have small':=mem_range.mp hj
  let m:=L+i-j
  have sum:m+j=L+i:=by dsimp [m];omega
  have shift:m • d+j • d=L • d+i • d:=by rw [←add_nsmul,←add_nsmul,sum]
  apply mem_biUnion.mpr
  refine ⟨m,mem_range.mpr (by dsimp [m];omega),mem_vadd_finset.mpr ⟨x,hx,?_⟩⟩
  change m • d+x=L • d+(x+(i • d-j • d))
  rw [eq_sub_iff_add_eq.mpr shift];abel

#print axioms segment_card
#print axioms sweep_card
#print axioms segment_difference_cover
end Green33DifferenceMixing
