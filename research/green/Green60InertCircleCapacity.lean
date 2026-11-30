import Mathlib

/-! # Residues of a projected circle over fields where minus one is a nonsquare -/

namespace Green60InertCircleCapacity

open Finset
open scoped Classical

variable {F : Type*} [Field F]

noncomputable def fold (s u : F) : F := (u+s/u)/2

theorem exclusion (inert : ¬IsSquare (-1 : F)) (two : (2:F)≠0) {s u : F}
    (hu : u≠0) (regular : u^2≠s) : ¬∃ y : F,(fold s u)^2+y^2=s := by
  rintro ⟨y,hy⟩
  let v := (u-s/u)/2
  have vn : v≠0 := by
    intro h
    have e : u-s/u=0 := (div_eq_zero_iff.mp h).resolve_right two
    apply regular
    have := (eq_div_iff hu).mp (sub_eq_zero.mp e)
    simpa [sq] using this
  have eq : (fold s u)^2-v^2=s := by
    dsimp [fold,v]
    field_simp
    ring
  apply inert
  refine ⟨y/v,?_⟩
  field_simp [vn]
  linear_combination eq-hy

theorem fold_collision {s u v : F} (two : (2:F)≠0) (hu : u≠0) (hv : v≠0)
    (eq : fold s u=fold s v) : v=u ∨ v=s/u := by
  have e : u+s/u=v+s/v := (div_left_inj' two).mp eq
  field_simp at e
  have h : (v-u)*(v*u-s)=0 := by linear_combination -e
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr ((eq_div_iff hu).mpr (sub_eq_zero.mp h))

variable [Fintype F] [DecidableEq F]

theorem two_points (T : Finset F) (a b : F) (h : ∀ x∈T,x=a ∨ x=b) : T.card≤2 := by
  apply (card_le_card (show T⊆{a,b} by intro x hx; simpa using h x hx)).trans
  by_cases eq : a=b <;> simp [eq]

theorem roots_bound (s : F) : (univ.filter (fun u : F => u^2=s)).card≤2 := by
  classical
  let T := univ.filter (fun u : F => u^2=s)
  rcases T.eq_empty_or_nonempty with emp|⟨a,ha⟩
  · change T.card≤2
    simp [emp]
  · apply two_points T a (-a)
    intro x hx
    exact (Commute.all x a).sq_eq_sq_iff_eq_or_eq_neg.mp
      ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm)

noncomputable def candidates (s : F) : Finset F :=
  univ.filter fun x => ∃ y : F,x^2+y^2=s

theorem capacity (inert : ¬IsSquare (-1 : F)) (two : (2:F)≠0) (s : F) :
    2*(candidates s).card≤Fintype.card F+3 := by
  classical
  let bad := insert 0 (univ.filter fun u : F => u^2=s)
  let D := univ \ bad
  let C := candidates s
  have reg {u : F} (hu : u∈D) : u≠0 ∧ u^2≠s := by simpa [D,bad] using hu
  have size : bad.card≤3 := by
    have h := card_insert_le 0 (univ.filter fun u : F => u^2=s)
    have := roots_bound s
    dsimp only [bad]
    omega
  have H : D.card ≤ 2*(univ \ C).card := by
    refine card_le_mul_card_image_of_maps_to (f := fold s) ?_ 2 ?_
    · intro x hx
      simpa [C,candidates] using exclusion inert two (reg hx).1 (reg hx).2
    · intro b _
      let T := D.filter fun x => fold s x=b
      rcases T.eq_empty_or_nonempty with emp|⟨a,ha⟩
      · change T.card≤2
        simp [emp]
      · apply two_points T a (s/a)
        intro x hx
        exact fold_collision two (reg (mem_filter.mp ha).1).1 (reg (mem_filter.mp hx).1).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hx).2.symm)
  have total := card_sdiff_add_card_eq_card (subset_univ bad)
  have outer := card_sdiff_add_card_eq_card (subset_univ C)
  change D.card+bad.card=univ.card at total
  rw [card_univ] at total outer
  change 2*C.card≤_
  omega

end Green60InertCircleCapacity

#print axioms Green60InertCircleCapacity.capacity
