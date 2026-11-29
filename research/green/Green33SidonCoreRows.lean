import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

/-! Intersections of translated copies of a Sidon set in a finite abelian group. -/

namespace Green33SidonCore
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def forward (I : Finset G) (u : G) := I.image (u-·)
def backward (I : Finset G) (u : G) := I.image (·-u)

theorem forward_card (I : Finset G) (u : G) : (forward I u).card=I.card :=
  card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)

theorem backward_card (I : Finset G) (u : G) : (backward I u).card=I.card :=
  card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)

omit [DecidableEq G] in
private theorem row_difference {a b u v z : G} (h : u-a=z) (h' : v-b=z) : a-b=u-v := by
  calc a-b = (u-v)-((u-a)-(v-b)) := by abel
       _ = u-v := by rw [h,h'];simp

theorem parallel (I : Finset G) (sidon : IsSidon (I : Set G)) {u v : G} (ne : u≠v) :
    (forward I u ∩ forward I v).card≤1 := by
  apply card_le_one.mpr
  intro z hz t ht
  obtain ⟨a,ha,az⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨b,hb,bz⟩ := mem_image.mp (mem_inter.mp hz).2
  obtain ⟨c,hc,ct⟩ := mem_image.mp (mem_inter.mp ht).1
  obtain ⟨d,hd,dt⟩ := mem_image.mp (mem_inter.mp ht).2
  have d1 := row_difference az bz
  have d2 := row_difference ct dt
  have eq : a+d=c+b := by
    calc a+d=(a-b)+b+d := by abel
         _=(c-d)+b+d := by rw [d1.trans d2.symm]
         _=c+b := by abel
  rcases sidon a ha c hc d hd b hb eq with same|bad
  · simp only [←az,←ct,same.1]
  · exact (ne (sub_eq_zero.mp (d1.symm.trans (sub_eq_zero.mpr bad.1)))).elim

omit [DecidableEq G] in
private theorem reflected_sum {a b u v z : G} (h : u-a=z) (h' : b-v=z) : a+b=u+v := by
  calc a+b = (u+v)-((u-a)-(b-v)) := by abel
       _ = u+v := by rw [h,h'];simp

theorem opposite (I : Finset G) (sidon : IsSidon (I : Set G)) (u v : G) :
    (forward I u ∩ backward I v).card ≤ (if u+v∈I+I then 2 else 0) := by
  by_cases hit : u+v∈I+I
  · rw [if_pos hit]
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hit
    have sub : forward I u ∩ backward I v ⊆ {u-x,u-y} := by
      intro z hz
      obtain ⟨a,ha,az⟩ := mem_image.mp (mem_inter.mp hz).1
      obtain ⟨b,hb,bz⟩ := mem_image.mp (mem_inter.mp hz).2
      have eq := (reflected_sum az bz).trans hxy.symm
      rcases sidon a ha x hx b hb y hy eq with h|h <;> simp [←az,h.1]
    exact (card_le_card sub).trans card_le_two
  · rw [if_neg hit]
    have empty : forward I u ∩ backward I v=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨a,ha,az⟩ := mem_image.mp (mem_inter.mp hz).1
      obtain ⟨b,hb,bz⟩ := mem_image.mp (mem_inter.mp hz).2
      exact hit (mem_add.mpr ⟨a,ha,b,hb,reflected_sum az bz⟩)
    simp [empty]

#print axioms forward_card
#print axioms backward_card
#print axioms parallel
#print axioms opposite
end Green33SidonCore
