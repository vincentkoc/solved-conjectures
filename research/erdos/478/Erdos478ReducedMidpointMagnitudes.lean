import Erdos478MidpointFactorialCoordinates
import Erdos478CanonicalEndValues

/-! # Reduced magnitudes of the middle and end factorials -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

inductive Branch | front | back | right | left
  deriving DecidableEq

instance : Fintype Branch := ⟨{.front,.back,.right,.left},fun b => by cases b <;> simp⟩
abbrev Mark := (Fin 7) ⊕ (Branch × ℕ)

def corePair : Fin 7 → ℕ×ℕ := ![(1,1),(1,1),(2,1),(1,2),(1,1),(1,2),(2,1)]

def largePair (b : Branch) (k : ℕ) : ℕ×ℕ :=
  match b with
  | .front => ((k+3).factorial,1)
  | .back => (1,(k+3).factorial)
  | .right => (oddProduct (k+2),2^(k+2))
  | .left => (2^(k+2),oddProduct (k+2))

def coord : Mark → ℕ×ℕ := Sum.elim corePair (Function.uncurry largePair)

theorem odd_product_odd (j : ℕ) : Odd (oddProduct j) := by
  induction j with
  | zero => decide
  | succ j ih => exact ih.mul ⟨j,rfl⟩

theorem odd_product_pos (j : ℕ) : 0<oddProduct j := Nat.pos_of_ne_zero (fun e => by simpa [e] using odd_product_odd j)

theorem odd_product_three (k : ℕ) : 3≤oddProduct (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 3≤oddProduct (k+2)*(2*(k+2)+1)
    exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem coords_coprime (x : Mark) : (coord x).1.Coprime (coord x).2 := by
  rcases x with i|⟨b,k⟩
  · exact (by decide +kernel : ∀ i,(corePair i).1.Coprime (corePair i).2) i
  · have cop := (Nat.coprime_two_right.mpr (odd_product_odd (k+2))).pow_right (k+2)
    cases b <;> first | exact cop | exact cop.symm | simp [coord,largePair]

theorem cross_eq {a b c e : ℕ} (ab : a.Coprime b) (ce : c.Coprime e)
    (bp : 0<b) (eq : a*e=c*b) : (a,b)=(c,e) := by
  have bd : b∣e := ab.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left b c)
  have ed : e∣b := ce.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left e a)
  have same := Nat.dvd_antisymm bd ed
  subst e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right bp eq) rfl

theorem denom_pos (x : Mark) : 0<(coord x).2 := by
  rcases x with i|⟨b,k⟩
  · exact (by decide : ∀ i,0<(corePair i).2) i
  · cases b <;> first | exact Nat.factorial_pos _ | exact odd_product_pos _ | exact pow_pos (by decide : 0<2) _ | exact Nat.zero_lt_one

#print axioms coords_coprime
#print axioms cross_eq
end
end Erdos478.CentralWindows
