import Green51PatternRemovalBound

/-! # Counting simple patterns by successive edge replacement -/

open scoped Pointwise

open Finset
namespace Green51PoissonPatternCounts
open scoped Classical
variable {I X : Type*} [LinearOrder I] [Fintype I] [Fintype X] [Nonempty X]

noncomputable def pattern_density (E : Finset (I×I)) (R : I×I→X→X→Prop) : ℝ :=
  (∑ f : I→X,weight E R f)/(Fintype.card (I→X):ℝ)

theorem insert_error (E : Finset (I×I)) (R : I×I→X→X→Prop) {i j : I}
    (ordered : ∀ e∈E,e.1<e.2) (lt : i<j) (absent : (i,j)∉E) (p ε : ℝ)
    (cuts : ∀ U V : Finset X,
      |(∑ x∈U,∑ y∈V,relation_weight (R (i,j)) x y)-(U.card:ℝ)*V.card*p|≤ε*(Fintype.card X:ℝ)^2) :
    |pattern_density (insert (i,j) E) R-p*pattern_density E R|≤ε := by
  classical
  let h (f : I→X) := weight (insert (i,j) E) R f-p*weight E R f
  let n := (Fintype.card X:ℝ)^2
  let M := (Fintype.card (I→X):ℝ)
  have np : 0<n := by dsimp [n];positivity
  have mp : 0<M := by dsimp [M];positivity
  have total : |n*(∑ f,h f)|≤M*(ε*n) := by
    rw [←average_replacement i j lt.ne h]
    calc _ ≤ ∑ f : I→X,|(∑ x : X,∑ y : X,h (put f i j x y))| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _f : I→X,ε*n := sum_le_sum fun f _ => local_edge_error E R f ordered lt absent p _ cuts
         _ = _ := by simp [M]
  rw [abs_mul,abs_of_pos np] at total
  have bound : |∑ f,h f|≤ε*M :=
    (le_of_mul_le_mul_left (total.trans_eq (by ring)) np)
  have eq : pattern_density (insert (i,j) E) R-p*pattern_density E R=(∑ f,h f)/M := by
    dsimp [h,M,pattern_density]
    rw [sum_sub_distrib,←mul_sum]
    ring
  rw [eq,abs_div,abs_of_pos mp,div_le_iff₀ mp]
  exact bound

theorem pattern_estimate (E : Finset (I×I)) (R : I×I→X→X→Prop) (q : I×I→ℝ) {ε : ℝ}
    (ordered : ∀ e∈E,e.1<e.2) (probs : ∀ e∈E,0≤q e ∧ q e≤1)
    (cuts : ∀ e∈E,∀ U V : Finset X,
      |(∑ x∈U,∑ y∈V,relation_weight (R e) x y)-(U.card:ℝ)*V.card*q e|≤ε*(Fintype.card X:ℝ)^2) :
    |pattern_density E R-(∏ e∈E,q e)|≤E.card*ε := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [pattern_density,weight,accepts]
  | @insert e E outside ih =>
    have old (i : I×I) (hi : i∈E) : i∈insert e E := mem_insert_of_mem hi
    have size := ih (fun i hi => ordered i (old i hi)) (fun i hi => probs i (old i hi))
        (fun i hi => cuts i (old i hi))
    have here := mem_insert_self e E
    obtain ⟨i,j⟩ := e
    have first := insert_error E R (fun z hz => ordered z (old z hz)) (ordered _ here) outside (q (i,j)) ε (cuts _ here)
    have unit := probs _ here
    rw [prod_insert outside,card_insert_of_notMem outside,Nat.cast_add,Nat.cast_one]
    calc _ = |(pattern_density (insert (i,j) E) R-q (i,j)*pattern_density E R)+
                q (i,j)*(pattern_density E R-∏ z∈E,q z)| := by ring_nf
         _ ≤ _ := abs_add_le ..
         _ ≤ ε+1*((E.card:ℝ)*ε) := by
              rw [abs_mul,abs_of_nonneg unit.1]
              exact add_le_add first (mul_le_mul unit.2 size (abs_nonneg _) (by norm_num))
         _ = _ := by ring

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.pattern_density
#print axioms Green51PoissonPatternCounts.insert_error
#print axioms Green51PoissonPatternCounts.pattern_estimate
