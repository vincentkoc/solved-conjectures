import Green51LiftedSumsetProjections
import Green51SumsetFibres

/-! # Surviving mixed sums after puncturing full fibres -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51PeriodicRoots

variable {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] [Fintype Q] [Fintype H]
  [DecidableEq Q] [DecidableEq H]

theorem dense_pair (X Y : Finset H) (sz : Fintype.card H < X.card+Y.card) (z : H) : z ∈ X+Y := by
  classical
  by_contra miss
  let R := Y.image fun y => z-y
  have rc : R.card=Y.card := card_image_of_injective _ (fun _ _ eq => by simpa using eq)
  have dis : Disjoint X R := by
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact miss (mem_add.mpr ⟨_,ha,_,hb,sub_add_cancel _ _⟩)
  have cap := card_le_univ (X∪R)
  rw [card_union_of_disjoint dis,rc] at cap
  omega

theorem surviving_rows {B : Finset Q} (A : Finset (Q × H))
    (loss : ((lift B) \ A).card < Fintype.card H) {i j : Q}
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) :
    Fintype.card H < (rows A i).card + (rows A j).card := by
  classical
  let e (i : Q) : H ↪ Q × H := ⟨fun h => (i,h),fun _ _ eq => congrArg Prod.snd eq⟩
  let gone (i : Q) := (rows A i)ᶜ.map (e i)
  have inside {q : Q} (hq : q ∈ B) : gone q ⊆ (lift B) \ A := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := mem_map.mp hx
    apply mem_sdiff.mpr
    exact ⟨lift_mem.mpr hq,fun a => mem_compl.mp hh (by change (q,h) ∈ A at a; exact mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  have dis : Disjoint (gone i) (gone j) := by
    apply disjoint_left.mpr
    rintro x h g
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    obtain ⟨b,_,eq⟩ := mem_map.mp g
    exact ij (congrArg Prod.fst eq).symm
  have small := (card_le_card (union_subset (inside hi) (inside hj))).trans_lt loss
  rw [card_union_of_disjoint dis] at small
  simp only [gone,card_map,card_compl] at small
  have ai := card_le_univ (rows A i)
  have aj := card_le_univ (rows A j)
  omega

theorem robust_double (two : ∀ x : Q,x+x=0) (B : Finset Q) (large : 1 < B.card)
    (A : Finset (Q × H)) (inc : A ⊆ lift B) (loss : ((lift B) \ A).card < Fintype.card H) :
    A+A = lift (B+B) := by
  apply Subset.antisymm
  · rw [←lift_double]
    exact add_subset_add inc inc
  · rintro ⟨x,h⟩ hx
    have realize {q r : Q} (cap : Fintype.card H < (rows A q).card + (rows A r).card) :
        (q+r,h) ∈ A+A := by
      obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp (dense_pair _ _ cap h)
      exact mem_add.mpr ⟨(q,u),by simpa [rows] using hu,(r,v),by simpa [rows] using hv,Prod.ext rfl eq⟩
    obtain ⟨i,hi,j,hj,eq⟩ := mem_add.mp (lift_mem.mp hx)
    change i+j=x at eq
    by_cases ij : i = j
    · have x0 : x=0 := eq.symm.trans (ij ▸ two j)
      obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp large
      have spread := surviving_rows A loss ha hb ab
      by_cases big : Fintype.card H < (rows A a).card + (rows A a).card
      · simpa only [two,x0] using realize big
      · have big' : Fintype.card H < (rows A b).card + (rows A b).card := by omega
        simpa only [two,x0] using realize big'
    · simpa only [eq] using realize (surviving_rows A loss hi hj ij)

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.dense_pair
#print axioms Green51PeriodicRoots.surviving_rows
#print axioms Green51PeriodicRoots.robust_double
