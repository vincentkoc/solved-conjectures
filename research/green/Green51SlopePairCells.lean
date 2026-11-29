import Green51PrescribedImage

/-! # Counting ordered lifts to distinct slopes over a binary field -/

open Finset
open scoped Classical
namespace Green51SlopeFibres

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Ordered field parameters on two lines through the origin. Within one
label the two occurrences must have different parameters. -/
def cell (allowEqual : Bool) (a b u v : K) : ℕ :=
  ∑ x : K, ∑ y : K, if (allowEqual=true ∨ x≠y) ∧ x+y=u ∧ a*x+b*y=v then 1 else 0

private theorem one_coordinate (flag : Bool) (a b u v : K) :
    cell flag a b u v =
      ∑ x : K, if (flag=true ∨ x≠u-x) ∧ a*x+b*(u-x)=v then 1 else 0 := by
  unfold cell
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (u-x)]
  · simp
  · intro y _ ne
    have neq : x+y≠u := fun eq => ne (by linear_combination eq)
    simp [neq]
  · simp

theorem different_slopes (a b u v : K) (ne : a≠b) : cell true a b u v=1 := by
  rw [one_coordinate]
  let r := (v-b*u)/(a-b)
  have root (x : K) : a*x+b*(u-x)=v ↔ x=r := by
    rw [show x=r ↔ x*(a-b)=v-b*u from eq_div_iff (sub_ne_zero.mpr ne)]
    constructor <;> intro eq <;> linear_combination eq
  simp [root]

theorem equal_slope [CharP K 2] (a u v : K) :
    cell false a a u v = if u≠0 ∧ a*u=v then Fintype.card K else 0 := by
  rw [one_coordinate]
  have dif (x : K) : x≠u-x ↔ u≠0 := by
    have eq : x=u-x ↔ u=0 := by
      rw [eq_sub_iff_add_eq]
      have two : x+x=0 := CharTwo.add_self_eq_zero x
      simp only [two,eq_comm]
    exact not_congr eq
  have form (x : K) : a*x+a*(u-x)=a*u := by ring
  simp only [Bool.false_eq_true, false_or,dif,form]
  split <;> simp_all

end Green51SlopeFibres
#print axioms Green51SlopeFibres.different_slopes
#print axioms Green51SlopeFibres.equal_slope
