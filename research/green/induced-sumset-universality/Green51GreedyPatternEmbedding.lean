import Green51SizedWalshMixing

/-! # Constructing injective graph embeddings from candidate sets -/

open scoped Pointwise

open Finset
namespace Green51InducedSumsetUniversality
open scoped Classical
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Nonempty X]

noncomputable def candidates (R : I→I→X→X→Prop) (D : I→Finset X) (a j : I) (x : X) : Finset X :=
  ((D j).filter (R a j x)).erase x

def realization (S : Finset I) (R : I→I→X→X→Prop) (D : I→Finset X) : Prop :=
  ∃ f : I→X, (∀ i∈S,f i∈D i) ∧ Set.InjOn f (S:Set I) ∧
    ∀ i∈S,∀ j∈S,i≠j→R i j (f i) (f j)

theorem extend_labels {S : Finset I} {a : I} (ha : a∉S) (R : I→I→X→X→Prop)
    (sym : ∀ i j x y,R i j x y→R j i y x) (D : I→Finset X) {x : X} (hx : x∈D a)
    (smaller : realization S R (fun j => candidates R D a j x)) : realization (insert a S) R D := by
  classical
  obtain ⟨f,inside,inj,pattern⟩ := smaller
  have info {j : I} (hj : j∈S) : f j≠x ∧ f j∈D j ∧ R a j x (f j) := by
    have loc := mem_erase.mp (inside j hj)
    exact ⟨loc.1,mem_filter.mp loc.2⟩
  let g : I→X := fun i => if i=a then x else f i
  have at_a : g a=x := by simp [g]
  have at_old {j : I} (hj : j∈S) : g j=f j := by
    have ne : j≠a := fun h => ha (h ▸ hj)
    simp [g,ne]
  refine ⟨g,?_,?_,?_⟩
  · intro j h;rcases mem_insert.mp h with rfl|hj
    · rwa [at_a]
    · rw [at_old hj];exact (info hj).2.1
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|hin <;> rcases mem_insert.mp hj with rfl|hjn
    · rfl
    · rw [at_a,at_old hjn] at eq;exact False.elim ((info hjn).1 eq.symm)
    · rw [at_old hin,at_a] at eq;exact False.elim ((info hin).1 eq)
    · rw [at_old hin,at_old hjn] at eq;exact inj hin hjn eq
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|hin <;> rcases mem_insert.mp hj with rfl|hjn
    · exact False.elim (ne rfl)
    · rw [at_a,at_old hjn];exact (info hjn).2.2
    · rw [at_old hin,at_a];exact sym _ _ _ _ (info hin).2.2
    · rw [at_old hin,at_old hjn];exact pattern i hin j hjn ne

theorem greedy_embedding (R : I→I→X→X→Prop) (sym : ∀ i j x y,R i j x y→R j i y x)
    (T : ℕ→ℝ) (m : ℕ)
    (step : ∀ (S : Finset I) (a : I),a∉S→S.card< m→∀ D : I→Finset X,
      (∀ j∈insert a S,T (S.card+1)≤(D j).card) →
      ∃ x∈D a, ∀ j∈S,T S.card≤(candidates R D a j x).card)
    (S : Finset I) (size : S.card≤ m) (D : I→Finset X) (room : ∀ j∈S,T S.card≤(D j).card) :
    realization S R D := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty => exact ⟨fun _ => Classical.choice (inferInstance : Nonempty X),by simp,by simp,by simp⟩
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at room size
    obtain ⟨x,hx,rest⟩ := step S a ha (by omega) D room
    exact extend_labels ha R sym D hx (ih (by omega) _ rest)

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.candidates
#print axioms Green51InducedSumsetUniversality.realization
#print axioms Green51InducedSumsetUniversality.extend_labels
#print axioms Green51InducedSumsetUniversality.greedy_embedding
