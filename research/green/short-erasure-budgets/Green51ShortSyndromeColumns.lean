import Green51ShearErasureDistance

/-! # Detecting two and three erasures using binary syndrome columns -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51ShortErasureBudgets

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

def detects (H : Fin n → V) (d : ℕ) : Prop :=
  ∀ D : Finset (Fin n),D.Nonempty → D.card≤d → ∑ i∈D,H i ≠ 0

theorem detects_mono {H : Fin n → V} {d e : ℕ} (good : detects H d) (small : e≤d) : detects H e :=
  fun D non bound => good D non (bound.trans small)

theorem detects_two (H : Fin n → V) :
    detects H 2 ↔ (∀ i,H i≠0) ∧ Function.Injective H := by
  classical
  constructor
  · intro good
    constructor
    · intro i
      simpa using good {i} (by simp) (by simp)
    · intro i j eq
      by_contra h
      have fail := good {i,j} (by simp) (by simp [h])
      simpa [h,eq,ZModModule.add_self] using fail
  · rintro ⟨non,inj⟩ D ne small
    have pos := card_pos.mpr ne
    rcases (show D.card=1 ∨ D.card=2 by omega) with one|two
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      simpa using non i
    · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
      simp only [sum_insert (by simpa using ij : i∉({j}:Finset (Fin n))),sum_singleton]
      intro zero
      exact ij (inj (by calc H i = -H j := eq_neg_of_add_eq_zero_left zero
                             _ = H j := ZModModule.neg_eq_self _))

theorem detects_three (H : Fin n → V) :
    detects H 3 ↔ detects H 2 ∧ ∀ i j k, H i+H j≠H k := by
  classical
  constructor
  · intro good
    have two := detects_mono good (by decide : 2≤3)
    obtain ⟨non,_⟩ := (detects_two H).mp two
    refine ⟨two,?_⟩
    intro i j k eq
    by_cases a : i=j
    · subst j;exact non k (by simpa [ZModModule.add_self] using eq.symm)
    by_cases b : i=k
    · subst k;exact non j (add_left_cancel (show H i+H j=H i+0 by simpa using eq))
    by_cases c : j=k
    · subst k;exact non i (add_right_cancel (show H i+H j=0+H j by simpa using eq))
    have fail := good {i,j,k} (by simp) (by simp [a,b,c])
    apply fail
    simpa [a,b,c,←add_assoc,eq,ZModModule.add_self]
  · rintro ⟨two,avoid⟩ D ne small
    by_cases bound : D.card≤2
    · exact two D ne bound
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (by omega : D.card=3)
    simp [ij,ik,jk,←add_assoc]
    intro zero
    exact avoid i j k (by calc H i+H j = -H k := eq_neg_of_add_eq_zero_left zero
                               _ = H k := ZModModule.neg_eq_self _)

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.detects
#print axioms Green51ShortErasureBudgets.detects_mono
#print axioms Green51ShortErasureBudgets.detects_two
#print axioms Green51ShortErasureBudgets.detects_three
