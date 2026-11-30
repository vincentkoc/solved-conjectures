import Green51GraphDoubleConcentration
import Mathlib.Algebra.Order.Chebyshev

/-! # The global mean and variance of the double of a random graph -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
  [Fintype X] [AddCommGroup X] [Module (ZMod 2) X]
  [Fintype Y] [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

noncomputable def mean_total (s q : ℕ) : ℝ := 1+((s-1:ℕ):ℝ)*image_center q (s/2)

theorem sum_centers (q : ℕ) :
    (∑ a : X, row_center q (Fintype.card X/2) a)=mean_total (Fintype.card X) q := by
  classical
  rw [←sum_erase_add _ _ (mem_univ (0:X))]
  have off : (∑ a ∈ univ.erase (0:X), row_center q (Fintype.card X/2) a)=
      ∑ _a ∈ univ.erase (0:X), image_center q (Fintype.card X/2) :=
    sum_congr rfl fun a ha => if_neg (ne_of_mem_erase ha)
  rw [off]
  simp [mean_total,row_center,card_erase_of_mem,Nat.cast_sub,add_comm]

theorem total_first (E : V ≃+ X×Y) (hq : 2≤Fintype.card Y) :
    (∑ f : X → Y, ((sample E.toEquiv f+sample E.toEquiv f).card:ℝ))=
      (Fintype.card Y:ℝ)^Fintype.card X*mean_total (Fintype.card X) (Fintype.card Y) := by
  classical
  simp_rw [double_as_rows E,Nat.cast_sum]
  rw [sum_comm,←sum_centers (X:=X),mul_sum]
  exact sum_congr rfl fun a _ => row_first a hq

theorem total_deviation (E : V ≃+ X×Y) (hq : 2≤Fintype.card Y) :
    (∑ f : X → Y, (((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)-
      mean_total (Fintype.card X) (Fintype.card Y))^2) ≤
      (Fintype.card Y:ℝ)^Fintype.card X*(Fintype.card X:ℝ)^2*Fintype.card Y := by
  classical
  let D := fun (f : X → Y) (a : X) => ((row_values f a).card:ℝ)-row_center (Fintype.card Y) (Fintype.card X/2) a
  have eq (f : X → Y) : ((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)-mean_total (Fintype.card X) (Fintype.card Y)=∑ a : X, D f a := by
    rw [double_as_rows E,Nat.cast_sum,←sum_centers (X:=X)]
    exact (sum_sub_distrib ..).symm
  simp_rw [eq]
  calc
    _ ≤ ∑ f : X → Y, (Fintype.card X:ℝ)*∑ a : X, (D f a)^2 := by
      apply sum_le_sum
      intro f _
      simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=D f)
    _ = (Fintype.card X:ℝ)*∑ a : X, ∑ f : X → Y, (D f a)^2 := by rw [←mul_sum,sum_comm]
    _ ≤ (Fintype.card X:ℝ)*∑ _a : X, (Fintype.card Y:ℝ)^Fintype.card X*Fintype.card Y := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun a _ => row_variance a hq
    _ = _ := by simp [sq];ring

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.mean_total
#print axioms Green51TypicalGraphDoubles.sum_centers
#print axioms Green51TypicalGraphDoubles.total_first
#print axioms Green51TypicalGraphDoubles.total_deviation
