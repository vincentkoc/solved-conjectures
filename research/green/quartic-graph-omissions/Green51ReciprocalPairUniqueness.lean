import Mathlib

/-! # The additive energy of the punctured reciprocal graph -/

open scoped Pointwise

open Finset

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2]

def point (x : Kˣ) : K×K := ((x:K),(x:K)⁻¹)

theorem reciprocal_pair {x y a b : Kˣ} (diff : x≠y) (eq : point x+point y=point a+point b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have sum : (x:K)+y=(a:K)+b := congrArg Prod.fst eq
  have sameInv : (x:K)⁻¹ + (y:K)⁻¹ = (a:K)⁻¹ + (b:K)⁻¹ := congrArg Prod.snd eq
  have ns : (x:K)+y≠0 := fun h => diff (Units.ext (add_right_cancel (h.trans (CharTwo.add_self_eq_zero (y:K)).symm)))
  have invs (w v : Kˣ) : (w:K)⁻¹ + (v:K)⁻¹ = ((w:K)+v)/((w:K)*v) := by
    field_simp <;> ring
  rw [invs,invs,←sum] at sameInv
  have product : (x:K)*y=(a:K)*b := by
    have h := (div_eq_div_iff (mul_ne_zero x.ne_zero y.ne_zero) (mul_ne_zero a.ne_zero b.ne_zero)).mp sameInv
    exact (mul_left_cancel₀ ns h).symm
  have roots : ((x:K)-a)*((x:K)-b)=0 := by
    linear_combination (x:K)*sum-product
  rcases mul_eq_zero.mp roots with h|h
  · have same := Units.ext (sub_eq_zero.mp h)
    subst a
    exact Or.inl ⟨rfl,Units.ext (add_left_cancel sum)⟩
  · have same := Units.ext (sub_eq_zero.mp h)
    subst b
    rw [add_comm (a:K)] at sum
    exact Or.inr ⟨rfl,Units.ext (add_left_cancel sum)⟩

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.reciprocal_pair
