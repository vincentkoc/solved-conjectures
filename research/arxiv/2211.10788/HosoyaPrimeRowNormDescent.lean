import Mathlib

/-! Positive integral solutions of the two Fibonacci norm equations. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def adjacentNorm (a b : ℕ) : ℤ := (b:ℤ)^2-(a:ℤ)*b-(a:ℤ)^2

theorem norm_predecessor {a b : ℕ} (ab : a≤b) :
    adjacentNorm (b-a) a= -adjacentNorm a b := by
  unfold adjacentNorm
  rw [Nat.cast_sub ab]
  ring

theorem norm_pair_is_fibonacci (a b : ℕ) (ab : a≤b)
    (norm : adjacentNorm a b=1 ∨ adjacentNorm a b= -1) :
    ∃ n : ℕ,a=fib n ∧ b=fib (n+1) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases az : a=0
    · subst a
      obtain e|e:=norm <;> simp [adjacentNorm] at e
      · have eq : b=1:=by nlinarith
        exact ⟨0,rfl,by simpa using eq⟩
      · exfalso;nlinarith [sq_nonneg (b:ℤ)]
    by_cases same : a=b
    · subst b
      obtain e|e:=norm <;> simp [adjacentNorm] at e
      · exfalso;nlinarith [sq_nonneg (a:ℤ)]
      · have eq : a=1:=by nlinarith
        exact ⟨1,by simpa using eq,by simpa using eq⟩
    have lt : a<b:=by omega
    have bound : b≤a+a := by
      by_contra! big
      have bb : (0:ℤ)≤(b:ℤ)-2*a-1 := by omega
      have aa : (1:ℤ)≤(a:ℤ) := by omega
      obtain e|e:=norm <;> unfold adjacentNorm at e <;>
        nlinarith [mul_nonneg bb (show (0:ℤ)≤(b:ℤ)+a+1 by positivity),sq_nonneg (a:ℤ)]
    have pre:=norm_predecessor ab
    have nh : adjacentNorm (b-a) a=1 ∨ adjacentNorm (b-a) a= -1 := by
      rcases norm with h|h <;> rw [pre,h] <;> norm_num
    obtain ⟨n,ea,eb⟩:=ih a lt (b-a) (by omega) nh
    exact ⟨n+1,eb,by rw [show n+1+1=n+2 by omega,fib_add_two,←ea,←eb];omega⟩

#print axioms norm_pair_is_fibonacci
end Arxiv.«2211.10788».DeterminantRows
