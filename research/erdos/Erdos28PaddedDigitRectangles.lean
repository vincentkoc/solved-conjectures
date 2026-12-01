import Erdos28ComplementaryDigitSwitches
import Mathlib.Algebra.BigOperators.Fin

/-! Fixed-length words, including leading zeroes, parameterize every
integer below the radix power exactly once. In a nonempty rectangular
word set the number of nonsingleton blocks controls an ordered sum. -/

open Finset AdditiveCombinatorics Erdos28ComplementaryDigitSwitches

namespace Erdos28PaddedDigitRectangles

variable {B t : ℕ}

def weight (B : ℕ) (i : Fin t) (a : Fin B) : ℕ := a.val * B^i.val

def number (x : Fin t → Fin B) : ℕ := (finFunctionFinEquiv x).val

theorem number_eq (x : Fin t → Fin B) : number x=value (weight B) x := finFunctionFinEquiv_apply x

theorem number_lt (x : Fin t → Fin B) : number x < B^t := (finFunctionFinEquiv x).isLt

theorem number_injective : Function.Injective (@number B t) :=
  Fin.val_injective.comp finFunctionFinEquiv.injective

def free (P : Fin t → Finset (Fin B)) := univ.filter fun i => 1 < (P i).card

theorem differing_words (P : Fin t → Finset (Fin B)) (ne : ∀ i,(P i).Nonempty) :
    ∃ x y : Fin t → Fin B,(∀ i,x i∈P i) ∧ (∀ i,y i∈P i) ∧ ∀ i∈free P,x i≠y i := by
  classical
  choose x hx using ne
  have pick (i : Fin t) : ∃ y∈P i, i∈free P → x i ≠ y := by
    by_cases hi : i∈free P
    · have h := (mem_filter.mp hi).2
      obtain ⟨y,hy,hxy⟩ := exists_mem_ne h (x i)
      exact ⟨y,hy,fun _ => hxy.symm⟩
    · exact ⟨x i,hx i,fun h => (hi h).elim⟩
  choose y hy hxy using pick
  exact ⟨x,y,hx,hy,hxy⟩

theorem rich_sum (A : Set ℕ) (P : Fin t → Finset (Fin B)) (ne : ∀ i,(P i).Nonempty)
    (accepted : ∀ x,(∀ i,x i∈P i) → number x∈A) :
    ∃ z < 2*B^t,2^(free P).card ≤ sumRep A z := by
  classical
  obtain ⟨x,y,hx,hy,hxy⟩ := differing_words P ne
  have r := representation_cube (weight B) (by
    intro a b eq
    exact number_injective (by simpa only [number_eq] using eq))
    A P (fun f h => by simpa only [←number_eq] using accepted f h) x y hx hy (free P) hxy
  rw [←number_eq,←number_eq] at r
  exact ⟨_,by have := number_lt x; have := number_lt y; omega,r⟩

theorem volume (P : Fin t → Finset (Fin B)) :
    (Fintype.piFinset P).card ≤ B^(free P).card := by
  classical
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ i : Fin t,if i∈free P then B else 1 := by
      apply prod_le_prod'
      intro i _
      by_cases h : i∈free P
      · simpa only [if_pos h,Fintype.card_fin] using (card_le_univ (P i))
      · have val : (P i).card ≤ 1 := by simpa [free] using h
        simpa only [if_neg h] using val
    _ = _ := by simp

theorem bounded_volume (A : Set ℕ) (P : Fin t → Finset (Fin B))
    (accepted : ∀ x,(∀ i,x i∈P i) → number x∈A) (h : ℕ)
    (cap : ∀ z < 2*B^t,sumRep A z < 2^(h+1)) (hb : 1 ≤ B) :
    (Fintype.piFinset P).card ≤ B^h := by
  classical
  by_cases ne : ∀ i,(P i).Nonempty
  · obtain ⟨z,hz,hr⟩ := rich_sum A P ne accepted
    have lt := hr.trans_lt (cap z hz)
    have fr : (free P).card ≤ h := by
      by_contra! bad
      exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) bad)
    exact (volume P).trans (Nat.pow_le_pow_right hb fr)
  · obtain ⟨i,hi⟩ := not_forall.mp ne
    have emp : Fintype.piFinset P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x mem
      exact hi ⟨_,Fintype.mem_piFinset.mp mem i⟩
    simp [emp]

end Erdos28PaddedDigitRectangles
