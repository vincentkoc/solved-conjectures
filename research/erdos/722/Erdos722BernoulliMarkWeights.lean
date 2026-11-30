import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Finite product probabilities for independent marks on a set, including
restriction to disjoint coordinate sets and the cardinality transform. -/
namespace Erdos722.UnavoidableOverlap
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def weight (q : ℝ) (V P : Finset X) : ℝ := q^P.card*(1-q)^(V.card-P.card)
def average (V : Finset X) (q : ℝ) (f : Finset X → ℝ) := ∑ P∈V.powerset,weight q V P*f P

omit [DecidableEq X] in
theorem average_empty (q : ℝ) (f : Finset X → ℝ) : average ∅ q f=f ∅ := by simp [average,weight]

theorem average_insert {x : X} {V : Finset X} (fresh : x∉V) (q : ℝ) (f : Finset X → ℝ) :
    average (insert x V) q f=(1-q)*average V q f+q*average V q (fun P => f (insert x P)) := by
  simp only [average,sum_powerset_insert fresh,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro P hP
    have size := card_le_card (mem_powerset.mp hP)
    simp only [weight,card_insert_of_notMem fresh,show V.card+1-P.card=V.card-P.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro P hP
    have no : x∉P := fun hx => fresh (mem_powerset.mp hP hx)
    simp only [weight,card_insert_of_notMem fresh,card_insert_of_notMem no,Nat.add_sub_add_right,pow_succ]
    ring

theorem average_const (V : Finset X) (q c : ℝ) : average V q (fun _ => c)=c := by
  induction V using Finset.induction_on with
  | empty => exact average_empty ..
  | insert x V no ih => rw [average_insert no,ih];ring

omit [DecidableEq X] in
theorem average_mono {V : Finset X} {q : ℝ} (lo : 0≤q) (hi : q≤1)
    {f g : Finset X → ℝ} (h : ∀ P⊆V,f P≤g P) : average V q f≤average V q g := by
  apply sum_le_sum
  intro P hP
  exact mul_le_mul_of_nonneg_left (h P (mem_powerset.mp hP))
    (mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _))

omit [DecidableEq X] in
theorem average_linear (V : Finset X) (q a b : ℝ) (f g : Finset X → ℝ) :
    average V q (fun P => a*f P+b*g P)=a*average V q f+b*average V q g := by
  simp only [average,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun P _ => by ring

theorem average_union {U V : Finset X} (dis : Disjoint U V) (q : ℝ) (f : Finset X → ℝ) :
    average (U∪V) q f=average U q (fun P => average V q (fun Q => f (P∪Q))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [average_empty]
  | insert x U hx ih =>
    have hv : x∉V := fun h => disjoint_left.mp dis (mem_insert_self ..) h
    have d : Disjoint U V := disjoint_of_subset_left (subset_insert ..) dis
    rw [insert_union,average_insert (by simp [hx,hv]),average_insert hx,ih d,ih d]
    simp only [insert_union]

omit [DecidableEq X] in
theorem average_scale (V : Finset X) (q c : ℝ) (f : Finset X → ℝ) :
    average V q (fun P => c*f P)=c*average V q f := by simp [average,mul_left_comm,mul_sum]

theorem count_transform (V : Finset X) (q z : ℝ) :
    average V q (fun P => z^P.card)=(1-q+q*z)^V.card := by
  induction V using Finset.induction_on with
  | empty => simp [average_empty]
  | insert x V no ih =>
    rw [average_insert no,card_insert_of_notMem no,pow_succ,ih]
    have eq : average V q (fun P => z^(insert x P).card)=z*average V q (fun P => z^P.card) := by
      rw [←average_scale]
      apply sum_congr rfl
      intro P hP
      have noP : x∉P := fun h => no (mem_powerset.mp hP h)
      simp [card_insert_of_notMem noP,pow_succ,mul_comm]
    rw [eq,ih];ring

theorem expected_marks (V : Finset X) (q : ℝ) :
    average V q (fun P => (P.card:ℝ))=q*V.card := by
  induction V using Finset.induction_on with
  | empty => simp [average_empty]
  | insert x V no ih =>
    rw [average_insert no,ih,card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]
    have eq : average V q (fun P => ((insert x P).card:ℝ))=
        average V q (fun P => (P.card:ℝ)+1) := by
      apply sum_congr rfl
      intro P hP
      have noP : x∉P := fun h => no (mem_powerset.mp hP h)
      simp [card_insert_of_notMem noP]
    have lin := average_linear V q 1 1 (fun P => (P.card:ℝ)) (fun _ => 1)
    simp only [one_mul,average_const] at lin
    rw [eq,lin,ih];ring

#print axioms average_insert
#print axioms average_union
#print axioms count_transform
#print axioms expected_marks
end
end Erdos722.UnavoidableOverlap
