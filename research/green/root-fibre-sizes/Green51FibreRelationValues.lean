import Green51RootFibreMaskData
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! # Evaluation of binary relations on a list of fibre labels -/

open scoped Pointwise

namespace Green51PossibleRootFibres

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def value (k : ℕ) (L : ℕ → V) (z : ℕ) : V :=
  ∑ i : Fin (k+1), if z.testBit i.val then L i.val else 0

@[simp] theorem value_zero (k : ℕ) (L : ℕ → V) : value k L 0 = 0 := by simp [value]

theorem value_xor (k : ℕ) (L : ℕ → V) (a b : ℕ) :
    value k L (a ^^^ b) = value k L a + value k L b := by
  simp only [value, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp [ZModModule.add_self]

@[simp] theorem value_singleton_bit {k i : ℕ} (L : ℕ → V) (hi : i ≤ k) :
    value k L (2 ^ i) = L i := by
  let t : Fin (k+1) := ⟨i,by omega⟩
  unfold value
  rw [Finset.sum_eq_single t]
  · simp [t,Nat.testBit_two_pow]
  · intro j _ hj
    have dif : i ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [Nat.testBit_two_pow,dif]
  · simp

theorem value_pair {k i j : ℕ} (L : ℕ → V) (hi : i < k) (hj : j < k) :
    value k L (pairMask (i,j)) = L i + L j := by
  simp [pairMask,value_xor,value_singleton_bit L hi.le,value_singleton_bit L hj.le]

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.value
#print axioms Green51PossibleRootFibres.value_zero
#print axioms Green51PossibleRootFibres.value_xor
#print axioms Green51PossibleRootFibres.value_singleton_bit
#print axioms Green51PossibleRootFibres.value_pair
