import GowersLongPermutationClasses
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Replicating every position of a word -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

def occurrences {k : ℕ} {A : Type*} [DecidableEq A] (v : Fin k → A) (a : A) :=
  Fintype.card {i // v i = a}

theorem total_occurrences {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (v : Fin k → A) :
    ∑ a, occurrences v a = k := by
  simpa only [occurrences,Fintype.card_sigma,Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv v)

def repeatWord {k : ℕ} {A : Type*} (r : ℕ) (v : Fin k → A) (i : Fin (k*r)) : A :=
  v (finProdFinEquiv.symm i).1

private def repeatedFiber {k : ℕ} {A : Type*} (r : ℕ) (v : Fin k → A) (a : A) :
    {i // repeatWord r v i = a} ≃ ({i // v i = a} × Fin r) where
  toFun i := (⟨(finProdFinEquiv.symm i.val).1,i.property⟩,(finProdFinEquiv.symm i.val).2)
  invFun p := ⟨finProdFinEquiv (p.1.val,p.2),by simpa [repeatWord] using p.1.property⟩
  left_inv i := by apply Subtype.ext; exact finProdFinEquiv.apply_symm_apply _
  right_inv p := by rcases p with ⟨⟨i,hi⟩,j⟩; simp

theorem repeated_occurrences {k : ℕ} {A : Type*} [DecidableEq A] (r : ℕ)
    (v : Fin k → A) (a : A) : occurrences (repeatWord r v) a = occurrences v a*r := by
  simpa only [occurrences,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_congr (repeatedFiber r v a)

theorem repeated_factor {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (r : ℕ) (v : Fin k → A) :
    multiplicityFactor (repeatWord r v) = ∏ a, ((occurrences v a)*r).factorial := by
  change (∏ a, (occurrences (repeatWord r v) a).factorial) = _
  simp only [repeated_occurrences]

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.total_occurrences
#print axioms Arxiv.«1609.08688».TypeClasses.repeated_occurrences
#print axioms Arxiv.«1609.08688».TypeClasses.repeated_factor
