import Green51PolynomialObservationCells

/-! # Adding independent observations on a finite abelian group -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51TwistedGraphs

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] [AddCommGroup V]

theorem mass_sum (f : X → V) (v : V) :
    mass f v=(∑ x : X,if f x=v then (1:ℝ) else 0)/(Fintype.card X:ℝ) := by
  classical
  simp [mass,Finset.sum_boole]

theorem mass_le_one (f : X → V) (v : V) : mass f v ≤ 1 := by
  classical
  by_cases nz : 0 < Fintype.card X
  · rw [mass,div_le_one (by exact_mod_cast nz)]
    exact_mod_cast (Finset.card_filter_le univ _).trans_eq (Finset.card_univ : univ.card=Fintype.card X)
  · simp [mass,show Fintype.card X=0 by omega]

theorem convolution (f : X → V) (g : Y → V) (v : V) :
    mass (fun xy : X×Y => f xy.1+g xy.2) v=∑ t : V,mass f t*mass g (v-t) := by
  classical
  simp_rw [mass_sum,div_mul_div_comm]
  rw [←sum_div,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  congr 1
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset X))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset Y))]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (f x)]
  · simp [eq_sub_iff_add_eq,add_comm]
  · intro b _ other
    simp [Ne.symm other]
  · intro hn
    exact (hn (mem_univ _)).elim

theorem translation_error {Z : Type*} [Fintype Z] (f : X → V) (h : Z → V) (g : Y → V) (v : V) :
    |mass (fun xy : X×Y => f xy.1+g xy.2) v-mass (fun zy : Z×Y => h zy.1+g zy.2) v| ≤
      ∑ t : V,|mass f t-mass h t| := by
  rw [convolution,convolution,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  rw [←sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ mass g (v-t) by unfold mass;positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) (mass_le_one _ _)

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.mass_sum
#print axioms Green51TwistedGraphs.mass_le_one
#print axioms Green51TwistedGraphs.convolution
#print axioms Green51TwistedGraphs.translation_error
