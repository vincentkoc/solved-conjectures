import HosoyaDeterminantRowDivisors

/-! The central Lucas value and the signed Lucas displacement in a physical row. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat
noncomputable section

def traceLucas (n : ℕ) : ℤ := 2*(fib (n+1):ℤ)-fib n

theorem trace_succ (n : ℕ) : traceLucas (n+2)=traceLucas n+traceLucas (n+1) := by
  unfold traceLucas
  rw [show n+2+1=n+1+2 by omega,fib_add_two (n:=n+1),fib_add_two (n:=n)]
  push_cast
  ring

theorem trace_three (n : ℕ) : traceLucas (n+3)=5*(fib n:ℤ)+2*traceLucas n := by
  rw [show n+3=n+1+2 by omega,trace_succ,trace_succ]
  unfold traceLucas
  rw [show n+1+1=n+2 by omega,fib_add_two]
  push_cast
  ring

theorem trace_adjacent (n : ℕ) :
    traceLucas (n+2)+traceLucas n=5*(fib (n+1):ℤ) := by
  rw [trace_succ]
  unfold traceLucas
  rw [show n+1+1=n+2 by omega,fib_add_two]
  push_cast
  ring

theorem fib_product_trace (a d : ℕ) :
    5*(fib a:ℤ)*fib (a+d)=traceLucas (a+a+d)-(-1:ℤ)^a*traceLucas d := by
  induction a with
  | zero => simp
  | succ a ih =>
    have f := congrArg (fun n : ℕ=>(n:ℤ)) (fib_add a (a+d))
    push_cast at f
    have l:=trace_adjacent (a+a+d)
    rw [show a+(a+d)+1=a+a+d+1 by omega] at f
    rw [show a+1+(a+1)+d=a+a+d+2 by omega,show a+1+d=(a+d)+1 by omega,pow_succ]
    linear_combination -l-5*f-ih

theorem cell_trace (a d : ℕ) :
    5*(cell a (a+d):ℤ)=traceLucas (a+a+d+3)-2*(-1:ℤ)^a*traceLucas d := by
  rw [cell_formula,show a+(a+d)=a+a+d by omega,trace_three]
  push_cast
  linear_combination 2*fib_product_trace a d

theorem fib_norm (n : ℕ) :
    (fib (n+1):ℤ)^2-(fib n:ℤ)*fib (n+1)-(fib n:ℤ)^2=(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+1=n+2 by omega,fib_add_two,pow_succ]
    push_cast
    linear_combination -ih

theorem lucas_norm (n : ℕ) :
    (traceLucas n)^2-5*(fib n:ℤ)^2=4*(-1:ℤ)^n := by
  unfold traceLucas
  linear_combination 4*fib_norm n

theorem trace_positive (n : ℕ) : 0<traceLucas n := by
  have h:=fib_mono (show n≤n+1 by omega)
  have p:=Nat.fib_pos.mpr (show 0<n+1 by omega)
  unfold traceLucas
  omega

#print axioms cell_trace
#print axioms lucas_norm
end
end Arxiv.«2211.10788».DeterminantRows
