import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

/-! # Filling prescribed sums while avoiding forbidden pairs -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green51ExactMasks
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

theorem add_pair (two : ∀ x : V,x+x = 0) (D B : Finset V) (zero : 0 ∉ D) (safe : Disjoint (B+B) D)
    (z : V) (allow : z ∉ D) (room : 2 * D.card * B.card < Fintype.card V) :
    ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card+2 ∧ Disjoint (C+C) D ∧ z ∈ C+C := by
  classical
  let bad := D+B
  let shift := bad.image fun x => x+z
  have sr : (bad ∪ shift).card < Fintype.card V := by
    have b : bad.card ≤ D.card * B.card := Finset.card_add_le
    have s : shift.card ≤ bad.card := card_image_le
    have u := card_union_le bad shift
    nlinarith only [room,b,s,u]
  obtain ⟨x,hx⟩ : ∃ x : V,x ∉ bad ∪ shift := by
    by_contra! all
    have eq := eq_univ_of_forall all
    rw [eq,card_univ] at sr
    omega
  have xz : x + (x+z) = z := by rw [←add_assoc,two,zero_add]
  have clean {p : V} (hp : p = x ∨ p = x+z) {b : V} (hb : b ∈ B) : p+b ∉ D := by
    intro hd
    have conflict : p ∈ bad := by
      have term := add_mem_add hd hb
      rwa [add_assoc,two,add_zero] at term
    rcases hp with rfl | rfl
    · exact hx (mem_union_left _ conflict)
    · exact hx (mem_union_right _ (mem_image.mpr ⟨x+z,conflict,by rw [add_assoc,two,add_zero]⟩))
  let C := insert x (insert (x+z) B)
  refine ⟨C,(subset_insert ..).trans (subset_insert ..),?_,?_,?_⟩
  · have a := card_insert_le x (insert (x+z) B)
    have b := card_insert_le (x+z) B
    dsimp only [C];omega
  · apply disjoint_left.mpr
    intro s hs hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
    simp only [C,mem_insert] at ha hb
    rcases ha with ha | ha | aB <;> rcases hb with hb | hb | bB
    · exact zero (by simpa only [ha,hb,two] using hd)
    · exact allow (by simpa only [ha,hb,xz] using hd)
    · exact clean (.inl ha) bB hd
    · exact allow (by simpa only [ha,hb,add_comm (x+z) x,xz] using hd)
    · exact zero (by simpa only [ha,hb,two] using hd)
    · exact clean (.inr ha) bB hd
    · exact clean (.inl hb) aB (by simpa only [add_comm b a] using hd)
    · exact clean (.inr hb) aB (by simpa only [add_comm b a] using hd)
    · exact disjoint_left.mp safe (add_mem_add aB bB) hd
  · exact mem_add.mpr ⟨x,mem_insert_self ..,x+z,mem_insert_of_mem (mem_insert_self ..),xz⟩

theorem fill_pairs (two : ∀ x : V,x+x = 0) (D B todo : Finset V) (zero : 0 ∉ D)
    (safe : Disjoint (B+B) D) (allowed : Disjoint todo D)
    (room : 2 * D.card * (B.card + 2 * todo.card) < Fintype.card V) :
    ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card + 2 * todo.card ∧ Disjoint (C+C) D ∧ todo ⊆ C+C := by
  classical
  induction todo using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,by simp,safe,empty_subset _⟩
  | @insert z R hz ih =>
    rw [card_insert_of_notMem hz] at room ⊢
    have low : Disjoint R D := allowed.mono_left (subset_insert ..)
    have fit : 2 * D.card * (B.card + 2 * R.card) < Fintype.card V :=
      (Nat.mul_le_mul_left _ (by omega)).trans_lt room
    obtain ⟨S,bs,sc,sd,cover⟩ := ih low fit
    obtain ⟨C,sC,cc,cd,rep⟩ := add_pair two D S zero sd z
      (disjoint_left.mp allowed (mem_insert_self ..)) ((Nat.mul_le_mul_left _ sc).trans_lt fit)
    refine ⟨C,bs.trans sC,by omega,cd,insert_subset rep (cover.trans ?_)⟩
    exact add_subset_add sC sC

end Green51ExactMasks

#print axioms Green51ExactMasks.add_pair
#print axioms Green51ExactMasks.fill_pairs
