import Green51FrobeniusCoverBudgetSpectrum

/-! # vertical multiplicity in the physical cubic omission count -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51PowerSubspaceCovers Green51FrobeniusCubicOrbit
open scoped Classical BigOperators

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def rows (P : K → K) (U : Submodule F K) : Finset K :=
  univ.filter (fun h => h≠0 ∧ P h∈U)

theorem group_rows {V : Type*} [Zero V] (f : K×K → V) :
    (kept f 0).card=∑ h : K,if h≠0 then (univ.filter (fun y : K => f (h,y)=0)).card else 0 := by
  classical
  rw [kept,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  by_cases nh : h=0
  · subst h
    simp only [ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
  · rw [if_pos nh,card_filter]
    apply sum_congr rfl
    intro y _
    by_cases hit : f (h,y)=0 <;> simp only [nh,hit,and_true,and_false,if_true,if_false,true_and,not_false_eq_true,if_pos nh]

theorem one_fibre {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (A B : K →ₗ[F] V) (x : K) :
    (univ.filter (fun y => A x+B y=0)).card=
      if x∈cancellationSpace A B then 2^(Module.finrank F B.ker) else 0 := by
  classical
  have eq : univ.filter (fun y => A x+B y=0)=univ.filter (fun y => B y= -A x) := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact fun z => eq_neg_of_add_eq_zero_right z
    · intro z;rw [z,add_neg_cancel]
  rw [eq,fibre_size]
  change (if -A x∈B.range then _ else _) = (if A x∈B.range then _ else _)
  simp

theorem orbit_count {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (P : K → K) (A B : K →ₗ[F] V) :
    (kept (joint P A B) 0).card=(rows P (cancellationSpace A B)).card*2^(Module.finrank F B.ker) := by
  classical
  rw [group_rows,rows,card_filter,sum_mul]
  apply sum_congr rfl
  intro h _
  have row : (univ.filter (fun y : K => joint P A B (h,y)=0)).card=if P h∈cancellationSpace A B then 2^Module.finrank F B.ker else 0 :=
    one_fibre A B (P h)
  rw [row]
  by_cases nh : h=0 <;> by_cases ins : P h∈cancellationSpace A B <;> simp [nh,ins]

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.group_rows
#print axioms Green51PowerOrbitOptima.one_fibre
#print axioms Green51PowerOrbitOptima.orbit_count
