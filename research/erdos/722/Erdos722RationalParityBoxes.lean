import Mathlib.Tactic

/-! # Finite rational sums for the two parity constants -/

namespace Erdos722.SlopeLimit
open Finset

def phiRat : ℕ → ℚ
  | 0 => 1
  | n+1 => phiRat n * (1-(1/2:ℚ)^(n+1))

def gapQuad (u v w : ℕ) :=
  4*(u^2+v^2+w^2)-(u+v+w)^2

def ratTerm (u v w : ℕ) : ℚ :=
  1/((2:ℚ)^(gapQuad u v w/4)*phiRat u*phiRat v*phiRat w)

def addTerms (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => addTerms f n+f n

theorem addTerms_sum (f : ℕ → ℚ) (n : ℕ) : addTerms f n=∑ i∈range n, f i := by
  induction n with
  | zero => simp [addTerms]
  | succ n ih => rw [addTerms,ih,sum_range_succ]

def boxTerm (e n : ℕ) : ℚ :=
  addTerms (fun u => addTerms (fun v => addTerms (fun w =>
    if (u+v+w)%2=e%2 then ratTerm u v w else 0) n) n) n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem even_box : (2529/100:ℚ)<boxTerm 0 7 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem odd_box : boxTerm 1 10<(425/10:ℚ) := by decide +kernel

#print axioms even_box
#print axioms odd_box
end Erdos722.SlopeLimit