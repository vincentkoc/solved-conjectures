import Green51FiniteRelationPivots

/-! # two distinct subset equations determine two coordinates -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51EvenRelationCovers

variable {J A V : Type*} [Fintype J] [Fintype A] [AddCommGroup V]

omit [Fintype J] [Fintype A] in
theorem recover_pivot (S : Finset J) {i : J} (hi : i ∈ S) (v : A → V) (inj : Function.Injective v)
    {x y : J → A} (sum_eq : ∑ a ∈ S,v (x a) = ∑ a ∈ S,v (y a))
    (rest_eq : ∀ a ∈ S, a ≠ i → x a = y a) : x i = y i := by
  classical
  apply inj
  have rest : ∑ a ∈ S.erase i,v (x a) = ∑ a ∈ S.erase i,v (y a) := by
    apply sum_congr rfl
    intro a ha
    rw [rest_eq a (mem_erase.mp ha).2 (mem_erase.mp ha).1]
  rw [← add_sum_erase S (fun a => v (x a)) hi,
      ← add_sum_erase S (fun a => v (y a)) hi,rest] at sum_eq
  exact add_right_cancel sum_eq

theorem two_extensions (S T : Finset J) (i j : J) (hi : i ∈ S) (outside : i ∉ T) (hj : j ∈ T)
    (v : A → V) (inj : Function.Injective v) (s t : V) :
    (univ.filter (fun x : J → A => (∑ a ∈ S,v (x a)) = s ∧ (∑ a ∈ T,v (x a)) = t)).card ≤
      Fintype.card A^(Fintype.card J-2) := by
  classical
  have ne : i ≠ j := fun eq => outside (eq ▸ hj)
  have bound := erase_bound ({i,j} : Finset J)
    (fun x : J → A => (∑ a ∈ S,v (x a)) = s ∧ (∑ a ∈ T,v (x a)) = t) (by
      intro x y hx hy eq
      have eqj : x j = y j := by
        apply recover_pivot T hj v inj (hx.2.trans hy.2.symm)
        intro a ha nj
        have ni : a ≠ i := fun same => outside (same ▸ ha)
        exact eq a (by simp [ni,nj])
      have outside_i (a : J) (ni : a ≠ i) : x a = y a := by
        by_cases nj : a = j
        · simpa [nj] using eqj
        · exact eq a (by simp [ni,nj])
      have eqi := recover_pivot S hi v inj (hx.1.trans hy.1.symm) (fun a _ ni => outside_i a ni)
      funext a
      by_cases hit : a = i
      · simpa [hit] using eqi
      · exact outside_i a hit)
  have slots : ({i,j} : Finset J).card = 2 := by simp [ne]
  rw [slots] at bound
  refine (le_of_eq ?_).trans bound
  apply congrArg Finset.card
  let P := fun x : J → A => (∑ a ∈ S,v (x a)) = s ∧ (∑ a ∈ T,v (x a)) = t
  exact congrArg (fun d : DecidablePred P => @Finset.filter _ P d univ) (Subsingleton.elim _ _)

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.recover_pivot
#print axioms Green51EvenRelationCovers.two_extensions
