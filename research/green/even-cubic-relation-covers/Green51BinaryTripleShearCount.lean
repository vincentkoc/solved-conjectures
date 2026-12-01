import Green51TripleShearCoordinates

/-! # exact enumeration of triples satisfying both zero sums -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

def balancedThree (K : Type*) [Field K] :=
  {w : Fin 3 → Kˣ×K // (∑ i, ((w i).1:K)) = 0 ∧ (∑ i, (w i).2) = 0}

noncomputable instance : Fintype (balancedThree K) :=
  inferInstanceAs (Fintype {w : Fin 3 → Kˣ×K // (∑ i, ((w i).1:K)) = 0 ∧ (∑ i, (w i).2) = 0})

theorem binary_sum_zero (x y z : K) : x+y+z = 0 ↔ z = x+y := by
  constructor
  · intro zero
    calc z = (x+y)+(x+y)+z := by rw [CharTwo.add_self_eq_zero,zero_add]
         _ = x+y := by rw [add_assoc,zero,add_zero]
  · rintro rfl
    exact CharTwo.add_self_eq_zero _

theorem nonzero_leading_sum {u v : Kˣ} : (u:K)+(v:K) ≠ 0 ↔ u ≠ v := by
  constructor
  · rintro h rfl
    exact h (CharTwo.add_self_eq_zero _)
  · intro h z
    apply h
    apply Units.ext
    calc (u:K) = u+(v+v) := by rw [CharTwo.add_self_eq_zero,add_zero]
         _ = v := by rw [← add_assoc,z,zero_add]

theorem third_determined (w : balancedThree K) :
    ((w.val 2).1:K) = (w.val 0).1 + ((w.val 1).1:K) ∧
    (w.val 2).2 = (w.val 0).2 + (w.val 1).2 := by
  obtain ⟨h1,h2⟩ := w.property
  rw [Fin.sum_univ_three] at h1 h2
  exact ⟨(binary_sum_zero _ _ _).mp h1,(binary_sum_zero _ _ _).mp h2⟩

noncomputable def tripleChoices : balancedThree K ≃ distinctLeading K × (K×K) where
  toFun w := (⟨((w.val 0).1,(w.val 1).1),nonzero_leading_sum.mp (by
    rw [←(third_determined w).1]
    exact (w.val 2).1.ne_zero)⟩,((w.val 0).2,(w.val 1).2))
  invFun p := ⟨![(p.1.val.1,p.2.1), (p.1.val.2,p.2.2),
      (Units.mk0 ((p.1.val.1:K)+(p.1.val.2:K)) (nonzero_leading_sum.mpr p.1.property),p.2.1+p.2.2)],by
    constructor <;> simp [Fin.sum_univ_three,CharTwo.add_self_eq_zero]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · apply Prod.ext
      · apply Units.ext
        exact (third_determined w).1.symm
      · exact (third_determined w).2.symm
  right_inv _ := rfl

theorem balanced_count :
    Fintype.card (balancedThree K) = (Fintype.card K-1)*(Fintype.card K-2)*Fintype.card K^2 := by
  rw [Fintype.card_congr (tripleChoices (K := K)),Fintype.card_prod,Fintype.card_prod,distinct_count,pow_two]

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.binary_sum_zero
#print axioms Green51EvenRelationCovers.nonzero_leading_sum
#print axioms Green51EvenRelationCovers.third_determined
#print axioms Green51EvenRelationCovers.balanced_count
