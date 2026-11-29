import HosoyaShiftedCofactorNonvanishing

/-! Frobenius either keeps the two Fibonacci roots or exchanges them.
For a forward offset the exchanged roots give the conjugate cofactor. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Polynomial

private theorem shifted_binet {K : Type*} [Field K] {a b : K} (ha : a^2=a+1) (hb : b^2=b+1)
    (r n : ℕ) :
    (a-b)*(lucasFibonacciSum (r+n):K)=
      ((lucasFibonacciSum (r+1):K)-b*lucasFibonacciSum r)*a^n-
      ((lucasFibonacciSum (r+1):K)-a*lucasFibonacciSum r)*b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp;ring
  | one => simp;ring
  | more n h₀ h₁ =>
    rw [←Nat.add_assoc,lucas_fibonacci_sum_recurrence,Nat.cast_add,mul_add,h₀,Nat.add_assoc r n 1,h₁,pow_add a n 2,pow_add b n 2,
      ha,hb,pow_succ a n,pow_succ b n]
    ring

private theorem linear_power {K : Type*} [Field K] {a b : K} (ha : a^2=a+1) (sum : a+b=1) (m : ℕ) :
    a^m=(Nat.fib (m+1):K)-b*Nat.fib m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ab : a*b=(-1:K) := by linear_combination a*sum-ha
    rw [pow_succ,ih,show m+1+1=m+2 by omega,Nat.fib_add_two,Nat.cast_add]
    linear_combination (Nat.fib (m+1):K)*sum-(Nat.fib m:K)*ab

theorem shifted_frobenius {q : ℕ} (qp : q.Prime) (away : q≠5) (r m : ℕ) :
    (lucasFibonacciSum (r+q*m):ZMod q)=lucasFibonacciSum (r+m) ∨
    (lucasFibonacciSum (r+q*m):ZMod q)=conjugateCofactor r m := by
  let _ : Fact q.Prime := ⟨qp⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨a,h⟩ := IsAlgClosed.exists_root (X^2-X-1 : K[X])
    (by have e : (X^2-X-1 : K[X]).degree=2 := by compute_degree!
        rw [e];decide)
  simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one] at h
  let b := 1-a
  have ha : a^2=a+1 := by linear_combination h
  have hb : b^2=b+1 := by dsimp [b];linear_combination h
  have s : a+b=1 := by dsimp [b];ring
  have ne : a-b≠0 := by
    intro eq
    dsimp [b] at eq
    have five : (5:K)=0 := by linear_combination (2*a-1)*eq-4*h
    exact away ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp ((CharP.cast_eq_zero_iff K q 5).mp five))
  let f := frobenius K q
  have fa : (f a)^2=f a+1 := by simpa using congrArg f ha
  have fs : f a+f b=1 := by simpa using congrArg f s
  have roots : (f a-a)*(f a-b)=0 := by linear_combination fa-ha+(a-f a)*s
  have e := shifted_binet ha hb r (q*m)
  rw [pow_mul,pow_mul] at e
  change (a-b)*(lucasFibonacciSum (r+q*m):K)=
    ((lucasFibonacciSum (r+1):K)-b*lucasFibonacciSum r)*(f a)^m-
    ((lucasFibonacciSum (r+1):K)-a*lucasFibonacciSum r)*(f b)^m at e
  have inj := (algebraMap (ZMod q) K).injective
  rcases mul_eq_zero.mp roots with fix|swap
  · left
    have ea := sub_eq_zero.mp fix
    have eb : f b=b := by linear_combination fs-s-ea
    rw [ea,eb,←shifted_binet ha hb r m] at e
    apply inj
    simpa only [map_natCast] using mul_left_cancel₀ ne e
  · right
    have ea := sub_eq_zero.mp swap
    have eb : f b=a := by linear_combination fs-s-ea
    rw [ea,eb,linear_power hb (by rw [add_comm];exact s : b+a=1),linear_power ha s] at e
    apply inj
    simp only [map_natCast,map_sub,map_mul,conjugateCofactor,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    apply mul_left_cancel₀ ne
    linear_combination e

#print axioms shifted_frobenius
end Arxiv.«2211.10788».ShiftedPrimeTails
