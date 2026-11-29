import Erdos722SteinerSlopeEditDistances
import Mathlib.Combinatorics.Hall.Basic

/-! # Affine planes available for an edit in any fixed nonzero base direction -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private theorem self_add (x : Cube d) : x+x=0 := by
  funext j
  exact (show ∀ a : ZMod 2,a+a=0 by decide) (x j)

def shifted (t : Cube d) (B : Block d) : Block d := by
  let f := fun x : Cube d => t+x
  refine ⟨B.val.image f,((cubeRule d).mem_blocks _).mpr ⟨?_,?_⟩⟩
  · rw [card_image_of_injective _ (show Function.Injective f from fun _ _ => add_left_cancel)]
    exact ((cubeRule d).isBlockDesign.1 _ B.prop)
  · rintro _ ha _ hb _ hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨x+y+z,(((cubeRule d).mem_blocks _).mp B.prop).2 x hx y hy z hz,?_⟩
    change t+(x+y+z)=t+x+(t+y)+(t+z)
    linear_combination -(self_add t)

def directionsOf (B : Block d) : Finset (Cube d) := (B.val ×ˢ B.val).image fun q => q.1+q.2

theorem shifted_directions (t : Cube d) (B : Block d) : directionsOf (shifted t B)=directionsOf B := by
  have pair (x y : Cube d) : t+x+(t+y)=x+y := by linear_combination self_add t
  ext v
  simp only [directionsOf,shifted,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨a,b,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨x,y,⟨hx,hy⟩,(pair x y).symm⟩
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    exact ⟨t+x,t+y,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,pair x y⟩

theorem origin_directions (B : Block d) (zero : 0∈B.val) : directionsOf B=B.val := by
  ext v
  simp only [directionsOf,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    have h := (((cubeRule d).mem_blocks _).mp B.prop).2 x hx 0 zero y hy
    simpa [cubeRule] using h
  · intro h
    exact ⟨0,v,⟨zero,h⟩,zero_add _⟩

theorem off_origin_plane (hd : 3≤d) (B : Block d) (zero : 0∈B.val) :
    ∃ C : Block d,0∉C.val ∧ directionsOf C=B.val := by
  obtain ⟨o,out⟩ := exterior_budget {B} (by simpa using zero) hd (by simp;omega)
  have off := out B (mem_singleton_self B)
  refine ⟨shifted o B,?_,(shifted_directions o B).trans (origin_directions B zero)⟩
  intro mem
  obtain ⟨z,hz,eq⟩ := mem_image.mp mem
  apply off
  have oz : o+z=0 := eq
  have same : o=z := by
    calc o = (o+z)+z := by rw [add_assoc,self_add,add_zero]
         _ = z := by rw [oz,zero_add]
  rwa [same]

def throughPair (x : Cube d) := (univ : Finset (Block d)).filter fun B => 0∈B.val ∧ x∈B.val
def available (x : Cube d) := (univ : Finset (Block d)).filter fun B => 0∉B.val ∧ x∈directionsOf B

theorem pair_choices {x : Cube d} (nx : x≠0) :
    2^d ≤ 2*(throughPair x).card+2 := by
  let D := throughPair x
  let rest (B : Block d) := (B.val.erase 0).erase x
  have covers : (univ : Finset (Cube d))⊆insert 0 (insert x (D.biUnion rest)) := by
    intro y _
    by_cases a : y=0
    · simp [a]
    by_cases b : y=x
    · simp [b]
    obtain ⟨B,h0,hx,hy,_⟩ := plane_inside (U:=⊤) (Submodule.mem_top) (Submodule.mem_top) nx a (Ne.symm b)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
      ⟨B,mem_filter.mpr ⟨mem_univ _,h0,hx⟩,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hy⟩⟩⟩))
  have card (B : Block d) (hb : B∈D) : (rest B).card=2 := by
    obtain ⟨_,h0,hx⟩ := mem_filter.mp hb
    change ((B.val.erase 0).erase x).card=2
    rw [card_erase_of_mem (mem_erase.mpr ⟨nx,hx⟩),card_erase_of_mem h0,
      (cubeRule d).isBlockDesign.1 _ B.prop]
  have bound := card_biUnion_le (s:=D) (t:=rest)
  rw [sum_congr rfl card,sum_const,nsmul_eq_mul] at bound
  change (D.biUnion rest).card≤D.card*2 at bound
  have a := card_le_card covers
  rw [card_univ,show Fintype.card (Cube d)=2^d by simp [Cube]] at a
  have b := card_insert_le 0 (insert x (D.biUnion rest))
  have c := card_insert_le x (D.biUnion rest)
  change _ ≤ 2*D.card+2
  omega

theorem available_card (hd : 3≤d) {x : Cube d} (nx : x≠0) : d ≤ (available x).card := by
  have existsC (B : Block d) (hb : B ∈ throughPair x) :
      ∃ C ∈ available x, directionsOf C=B.val := by
    obtain ⟨_,hz,hx⟩ := mem_filter.mp hb
    obtain ⟨C,off,eq⟩ := off_origin_plane hd B hz
    exact ⟨C,mem_filter.mpr ⟨mem_univ _,off,eq ▸ hx⟩,eq⟩
  choose! f hf eq using existsC
  have inj : Set.InjOn f (throughPair x) := fun B hb C hc same =>
    Subtype.ext ((eq B hb).symm.trans ((congrArg directionsOf same).trans (eq C hc)))
  have size := card_le_card_of_injOn f hf inj
  have room (n : ℕ) (hn : 3≤n) : 2*n+2≤2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have := room d hd
  have := pair_choices nx
  omega

#print axioms available_card
#print axioms off_origin_plane
end
end Erdos722.DiagonalPeriods
