import Green51PatternRectangularSections

/-! # A single edge replacement controlled by bipartite counts -/

open scoped Pointwise

open Finset
namespace Green51PoissonPatternCounts
open scoped Classical
variable {I X : Type*} [LinearOrder I] [Fintype X]

noncomputable def weight (E : Finset (I×I)) (R : I×I→X→X→Prop) (f : I→X) : ℝ :=
  if accepts E R f then 1 else 0

noncomputable def relation_weight (R : X→X→Prop) (x y : X) : ℝ :=
  if R x y then 1 else 0

theorem restricted_pair_sum (U V : Finset X) (g : X→X→ℝ) :
    (∑ x,∑ y, if x∈U ∧ y∈V then g x y else 0)=∑ x∈U,∑ y∈V,g x y := by
  classical
  calc _ = ∑ x,if x∈U then ∑ y∈V,g x y else 0 := by
            apply sum_congr rfl;intro x _
            by_cases h : x∈U <;> simp [h]
       _ = _ := by simp

theorem local_edge_error (E : Finset (I×I)) (R : I×I→X→X→Prop) (f : I→X) {i j : I}
    (ordered : ∀ e∈E,e.1<e.2) (lt : i<j) (absent : (i,j)∉E) (p D : ℝ)
    (cuts : ∀ U V : Finset X,
      |(∑ x∈U,∑ y∈V,relation_weight (R (i,j)) x y)-(U.card:ℝ)*V.card*p|≤D) :
    |∑ x : X,∑ y : X,(weight (insert (i,j) E) R (put f i j x y)-
      p*weight E R (put f i j x y))|≤D := by
  classical
  let U := left_choices E R f i j
  let V := right_choices E R f i j
  have row (x y : X) : weight (insert (i,j) E) R (put f i j x y)-p*weight E R (put f i j x y)=
      if x∈U ∧ y∈V then relation_weight (R (i,j)) x y-p else 0 := by
    have split : accepts (insert (i,j) E) R (put f i j x y) ↔
        R (i,j) x y ∧ accepts E R (put f i j x y) := by
      simp [accepts,put_left _ lt.ne,put_right]
    have both : accepts E R (put f i j x y) ↔ x∈U ∧ y∈V :=
      section_rect E R f ordered lt absent x y
    by_cases h : x∈U ∧ y∈V <;> by_cases b : R (i,j) x y <;>
      simp [weight,split,both,h,b,relation_weight]
  simp_rw [row]
  rw [restricted_pair_sum]
  have eq : (∑ x∈U,∑ y∈V,(relation_weight (R (i,j)) x y-p))=
      (∑ x∈U,∑ y∈V,relation_weight (R (i,j)) x y)-(U.card:ℝ)*V.card*p := by
    simp [sum_sub_distrib,mul_assoc]
  rw [eq]
  exact cuts U V

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.weight
#print axioms Green51PoissonPatternCounts.relation_weight
#print axioms Green51PoissonPatternCounts.restricted_pair_sum
#print axioms Green51PoissonPatternCounts.local_edge_error
