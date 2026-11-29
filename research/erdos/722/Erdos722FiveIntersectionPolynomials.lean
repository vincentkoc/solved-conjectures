import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! Polynomial evaluation of the binomial coefficients in five-point intersection classes. -/
namespace Erdos722.GlobalOverlap
noncomputable section

def falling (x : ℝ) : ℕ→ℝ
  | 0 => 1
  | k+1 => (x-k)*falling x k

theorem cast_falling {n k : ℕ} (bound : k≤n) : (n.descFactorial k:ℝ)=falling n k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),ih (by omega),falling]

theorem cast_choose {n k : ℕ} (bound : k≤n) : (n.choose k:ℝ)=falling n k/(k.factorial:ℝ) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n k
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr
  rw [←cast_falling bound,mul_comm,←Nat.cast_mul,←eq]

def blocks5 (v : ℝ) := v*(v-1)*(v-2)/60
def density5 (v : ℝ) := 2/((v-3)*(v-4))
def mean5 (v : ℝ) := blocks5 v*density5 v

def degree5 (v : ℝ) : ℕ→ℝ
  | 0 => (v-5)*(v^2-23*v+162)/60
  | 1 => 5*(v-5)*(v-14)/12
  | 2 => 10*(v-5)/3
  | _ => 0

#print axioms falling
#print axioms cast_falling
#print axioms cast_choose
#print axioms blocks5
#print axioms density5
#print axioms mean5
#print axioms degree5
end
end Erdos722.GlobalOverlap
