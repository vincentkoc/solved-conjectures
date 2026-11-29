import Erdos478ReducedMidpointMagnitudes

/-! # The only shared rational magnitudes lie among the seven central and end values -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

private theorem large_fact (k : ℕ) : 6≤(k+3).factorial :=
  (show 6=(3:ℕ).factorial by decide).le.trans (Nat.factorial_le (by omega))

private theorem large_pow (k : ℕ) : 4≤2^(k+2) :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+2 by omega)

private theorem odd_ne_pow (k j : ℕ) : oddProduct (k+2)≠2^(j+2) := by
  obtain ⟨v,e⟩ := odd_product_odd (k+2)
  rw [e,pow_succ]
  omega

theorem large_pair_injective : Function.Injective (Function.uncurry largePair) := by
  rintro ⟨b,k⟩ ⟨c,j⟩ eq
  have f (h : (k+3).factorial=(j+3).factorial) : k=j := by
    have s := EndWindows.size_injective (show EndWindows.size (k+2)=EndWindows.size (j+2) from h)
    omega
  have pw (h : 2^(k+2)=2^(j+2)) : k=j := by
    have s := Nat.pow_right_injective (by decide : 2≤2) h
    omega
  have fk := large_fact k
  have fj := large_fact j
  have pk := large_pow k
  have pj := large_pow j
  have ok := odd_product_three k
  have oj := odd_product_three j
  have a := odd_ne_pow k j
  have z := odd_ne_pow j k
  cases b <;> cases c <;> simp only [Function.uncurry,largePair,Prod.mk.injEq] at eq ⊢ <;> grind

theorem large_ne_core (b : Branch) (k : ℕ) (i : Fin 7) : largePair b k≠corePair i := by
  have small := (by decide : ∀ j,(corePair j).1≤2 ∧ (corePair j).2≤2) i
  have f := large_fact k
  have o := odd_product_three k
  have p := large_pow k
  intro e
  rw [←e] at small
  cases b <;> simp only [largePair] at small <;> omega

def determinant (x y : Mark) : ℤ :=
  (((coord x).1 : ℤ)*(coord y).2)^4-(((coord y).1 : ℤ)*(coord x).2)^4

theorem determinant_zero (x y : Mark) : determinant x y=0 ↔ coord x=coord y := by
  constructor
  · intro z
    have e := sub_eq_zero.mp z
    have n : ((coord x).1*(coord y).2)^4=((coord y).1*(coord x).2)^4 := by exact_mod_cast e
    have m : (coord x).1*(coord y).2=(coord y).1*(coord x).2 := Nat.pow_left_injective (by decide : 4≠0) n
    exact cross_eq (coords_coprime x) (coords_coprime y) (denom_pos x) m
  · intro e
    simp only [determinant,e,sub_self]

#print axioms large_pair_injective
#print axioms large_ne_core
#print axioms determinant_zero
end
end Erdos478.CentralWindows
