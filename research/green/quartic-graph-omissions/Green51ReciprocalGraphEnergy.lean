import Green51ReciprocalPairUniqueness

/-! # Counting collisions of ordered reciprocal pairs -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def collisions (x y : Kˣ) : Finset (Kˣ×Kˣ) := by
  classical
  exact univ.filter (fun ab => point x+point y=point ab.1+point ab.2)

theorem fixed_pair (x y : Kˣ) :
    (collisions x y).card ≤ (if x=y then Fintype.card Kˣ else 2) := by
  classical
  by_cases same : x=y
  · subst y;rw [if_pos rfl]
    let D := univ.image (fun a : Kˣ => (a,a))
    have sub : collisions x x⊆D := by
      rintro ⟨a,b⟩ hp
      have sum : (x:K)+x=(a:K)+b := congrArg Prod.fst (mem_filter.mp hp).2
      rw [CharTwo.add_self_eq_zero] at sum
      have eq : a=b := Units.ext (add_right_cancel (sum.symm.trans (CharTwo.add_self_eq_zero (b:K)).symm))
      exact mem_image.mpr ⟨a,mem_univ _,Prod.ext rfl eq⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · rw [if_neg same]
    have sub : collisions x y⊆{(x,y),(y,x)} := by
      rintro ⟨a,b⟩ hp
      rcases reciprocal_pair same (mem_filter.mp hp).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem reciprocal_energy :
    (∑ x : Kˣ,∑ y : Kˣ,(collisions x y).card) ≤ 3*(Fintype.card Kˣ)^2 := by
  classical
  let M := Fintype.card Kˣ
  have bound (x y : Kˣ) : (collisions x y).card ≤ (if y=x then M else 0)+2 := by
    have h := fixed_pair x y
    by_cases eq : y=x <;> simp_all [M,eq_comm] <;> omega
  calc _ ≤ ∑ x : Kˣ,∑ y : Kˣ,((if y=x then M else 0)+2) :=
          sum_le_sum (fun x _ => sum_le_sum (fun y _ => bound x y))
       _ = _ := by simp [sum_add_distrib,M];ring

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.fixed_pair
#print axioms Green51QuarticGraphs.reciprocal_energy
