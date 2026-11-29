import Erdos722TwoBlockHitBound

/-! The first two moments of the number of blocks shared with a random Steiner relabelling. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section

def loadAt {I Ω : Type*} [DecidableEq Ω] (F : Finset I) (E : I → Finset Ω) (w : Ω) :=
  (F.filter fun i => w∈E i).card

theorem load_total {I Ω : Type*} [DecidableEq Ω] (F : Finset I) (E : I→Finset Ω) (L : Finset Ω) :
    ∑ w∈L,loadAt F E w=∑ i∈F,(L∩E i).card := by
  simp only [loadAt,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter,filter_mem_eq_inter]

theorem load_square {I Ω : Type*} [DecidableEq Ω] [Fintype Ω] (F : Finset I) (E : I→Finset Ω) :
    ∑ w : Ω,(loadAt F E w)^2=∑ i∈F,∑ j∈F,(E i∩E j).card := by
  calc
    _ = ∑ w : Ω,∑ i∈F,if w∈E i then loadAt F E w else 0 := by
      apply sum_congr rfl
      intro w _
      rw [←sum_filter,sum_const,nsmul_eq_mul,pow_two]
      rfl
    _ = ∑ i∈F,∑ w : Ω,if w∈E i then loadAt F E w else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      simpa only [filter_mem_eq_inter,univ_inter] using load_total F E (E i)

variable {X : Type*} [Fintype X] [DecidableEq X]
def overlapScore (D T : Finset (Finset X)) := loadAt D (blockHit T)

/-- The factorial counts the equally likely point permutations in the average. -/
theorem overlap_first {t k : ℕ} {D T : Finset (Finset X)}
    (d : D.IsBlockDesign t k) (target : ∀ C∈T,C.card=k) (tk : t≤k) (km : k≤Fintype.card X) :
    (Fintype.card X-t).choose (k-t)*(∑ g : Perm X,overlapScore D T g) =
      Fintype.card (Perm X)*T.card := by
  let C := (Fintype.card X-t).choose (k-t)
  have eq := design_density d tk
  have ht : 0<D.card := by
    have n := Nat.choose_pos km
    by_contra! h;rw [show D.card=0 by omega,zero_mul] at eq;omega
  have one (A : Finset X) (a : A∈D) : D.card*(C*(blockHit T A).card)=Fintype.card (Perm X)*T.card := by
    rw [←Nat.mul_assoc,eq,blockHit_count T target (d.1 A a)]
  change C*(∑ g : Perm X,loadAt D (blockHit T) g)=_
  rw [load_total]
  simp only [univ_inter,mul_sum]
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [mul_sum]
  calc _ = ∑ _A∈D,Fintype.card (Perm X)*T.card := sum_congr rfl one
       _ = _ := by simp

theorem overlap_second {t k : ℕ} {D T : Finset (Finset X)} (d : D.IsBlockDesign t k)
    (target : uniqueThrough t T) (tk : t≤k) :
    let P := (Fintype.card X-k-t).choose (k-t)
    P*(∑ g : Perm X,(overlapScore D T g)^2)≤(P+D.card)*(∑ g : Perm X,overlapScore D T g) := by
  classical
  let P := (Fintype.card X-k-t).choose (k-t)
  change P*(∑ g : Perm X,(loadAt D (blockHit T) g)^2)≤(P+D.card)*(∑ g : Perm X,loadAt D (blockHit T) g)
  rw [load_square,load_total]
  simp only [univ_inter,mul_sum]
  apply sum_le_sum
  intro A a
  let E := blockHit T
  have off (B : Finset X) (b : B∈D.erase A) :
      P*(E A∩E B).card≤(E A).card :=
    second_block_hit d target tk a (mem_erase.mp b).2 (mem_erase.mp b).1.symm
  have cap := sum_le_sum off
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  have expand := sum_erase_add (s:=D) (f:=fun B => P*(E A∩E B).card) a
  rw [inter_self] at expand
  change ∑ B∈D,P*(E A∩E B).card≤(P+D.card)*(E A).card
  rw [←expand,add_mul]
  have room := Nat.mul_le_mul_right (E A).card (card_le_card (erase_subset A D))
  omega

#print axioms load_total
#print axioms load_square
#print axioms overlap_first
#print axioms overlap_second
end
end Erdos722.BlockRefinements
