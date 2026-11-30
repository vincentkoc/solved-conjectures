import GowersLongRepeatedWords

/-! # Realizing prescribed integer weights by an actual finite word -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

def marginalSum {A B R : Type*} [Fintype A] [DecidableEq B] [AddCommMonoid R]
    (q : A → B) (w : A → R) (b : B) : R :=
  ∑ a ∈ univ.filter (fun a => q a = b), w a

theorem sum_marginal {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B] [AddCommMonoid R]
    (q : A → B) (w : A → R) : ∑ b, marginalSum q w b = ∑ a, w a := by
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem marginal_occurrences {k : ℕ} {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (v : Fin k → A) (q : A → B) (b : B) :
    occurrences (fun i => q (v i)) b = marginalSum q (occurrences v) b := by
  classical
  simp only [marginalSum,occurrences,Fintype.card_subtype]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

/-- Any finite nonnegative integer weights, including zero cells, are realized exactly. -/
theorem realize_weights {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℕ) :
    ∃ v : Fin (∑ a, w a) → A, occurrences v = w := by
  classical
  let e : (Σ a, Fin (w a)) ≃ Fin (∑ a, w a) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => (e.symm i).1,?_⟩
  funext a
  let fiber : {p : (Σ b, Fin (w b)) // p.1 = a} ≃ Fin (w a) :=
    { toFun := fun ⟨⟨b,j⟩,h⟩ => Fin.cast (congrArg w h) j
      invFun := fun j => ⟨⟨a,j⟩,rfl⟩
      left_inv := by rintro ⟨⟨b,j⟩,rfl⟩; rfl
      right_inv := by intro j; rfl }
  let g : {i : Fin (∑ a, w a) // (e.symm i).1 = a} ≃ Fin (w a) :=
    (e.symm.subtypeEquiv (fun _ => Iff.rfl)).trans fiber
  simpa only [occurrences,Fintype.card_fin] using Fintype.card_congr g

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.sum_marginal
#print axioms Arxiv.«1609.08688».TypeClasses.marginal_occurrences
#print axioms Arxiv.«1609.08688».TypeClasses.realize_weights
