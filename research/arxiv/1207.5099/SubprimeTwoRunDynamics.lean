import FormalConjectures.Arxiv.«1207.5099».SubprimeFibonacci

/-! Averaging blocks and node steps in Conway's subprime Fibonacci recurrence. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

/-- Divisor used by the original step on a sum of at least two. -/
def divisor (n : ℕ) : ℕ := if n.Prime then 1 else n.minFac

theorem divisor_mul {n : ℕ} (hn : 2≤n) : divisor n*subprimePart n=n := by
  by_cases hp : n.Prime
  · simp [divisor,subprimePart,hn.not_gt,hp]
  · simp [divisor,subprimePart,hn.not_gt,hp,Nat.mul_div_cancel' (Nat.minFac_dvd n)]

def node (u : ℚ) (s : ℚ×ℚ) : ℚ×ℚ := (s.2,u*(s.1+s.2))

def liftPair (s : ℕ×ℕ) : ℚ×ℚ := (s.1,s.2)

theorem actual_step {s : ℕ×ℕ} (hs : 2 ≤ s.1+s.2) :
    liftPair (step s)=node (1/(divisor (s.1+s.2):ℚ)) (liftPair s) := by
  apply Prod.ext
  · rfl
  · change (subprimePart (s.1+s.2):ℚ) = 1/(divisor (s.1+s.2):ℚ)*((s.1:ℚ)+s.2)
    have hn : 0<divisor (s.1+s.2) := by unfold divisor; split <;> simp [Nat.minFac_pos]
    have hm : (divisor (s.1+s.2):ℚ)*(subprimePart (s.1+s.2):ℚ)=(s.1:ℚ)+s.2 := by
      exact_mod_cast divisor_mul hs
    have hz : (divisor (s.1+s.2):ℚ)≠0 := by exact_mod_cast hn.ne'
    field_simp
    linarith only [hm]

/-- The averaging block has eigenvalues one and minus one half. -/
def average (t : ℚ) (s : ℚ×ℚ) : ℚ×ℚ :=
  (((1+2*t)*s.1+(2-2*t)*s.2)/3,((1-t)*s.1+(2+t)*s.2)/3)

theorem average_iterate (n : ℕ) (s : ℚ×ℚ) : ((node (1/2))^[n]) s=average ((-1/2)^n) s := by
  induction n with
  | zero => ext <;> simp [average] <;> ring
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ]
    ext <;> simp only [node,average] <;> ring

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.actual_step
#print axioms Arxiv.«1207.5099».TwoRun.average_iterate
