import HosoyaPrimeNearestNumerators

/-! The prime-pair question at a common index from the smaller prospective prime. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Nat Real

theorem lower_fib_witness (m : ℕ) :
    0≤ coordinate true (lowerNeighborAtAddTwo m) (fib (m+2)) ∧
    |form (lowerNeighborAtAddTwo m) (fib (m+2))|=1 := by
  constructor
  · simp only [coordinate,orient,if_true,one_mul,lowerNeighborAtAddTwo,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have h:=fib_mono (show m≤ m+2 by omega)
    have e : (fib m:ℤ)≤ fib (m+2) := by exact_mod_cast h
    linarith
  · have e : form (lowerNeighborAtAddTwo m) (fib (m+2))=(-1:ℤ)^m := by
      simp only [form,lowerNeighborAtAddTwo,Nat.fib_add_two,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination fib_pair_norm m
    rw [e,abs_pow];simp

noncomputable def companion (p : ℕ) : ℕ := (round ((7*slope true-1)*p)).toNat

theorem recover_companion {m : ℕ} (h : 22≤ lowerNeighborAtAddTwo m) :
    companion (lowerNeighborAtAddTwo m)=lucasFibonacciSum (m+2) := by
  let p:=lowerNeighborAtAddTwo m
  let q:=lucasFibonacciSum (m+2)
  have sum : p+q=7*fib (m+2) := by simp [p,q,lowerNeighborAtAddTwo,lucasFibonacciSum,Nat.fib_add_two];omega
  obtain ⟨c,s⟩:=unit_score (by omega : 6≤ p) (lower_fib_witness m).1 (lower_fib_witness m).2
  change closest true p=(fib (m+2):ℤ) at c
  change (p:ℝ)*|(closest true p:ℝ)-slope true*p|≤1 at s
  rw [c] at s
  push_cast at s
  have fp : 22≤(p:ℝ) := by exact_mod_cast h
  have sr : (p:ℝ)+q=7*fib (m+2) := by exact_mod_cast sum
  let d:ℝ:=(fib (m+2):ℝ)-slope true*p
  change (p:ℝ)*|d|≤1 at s
  have near : |d|<1/14 := by nlinarith only [s,mul_nonneg (sub_nonneg.mpr fp) (abs_nonneg d)]
  rw [abs_lt] at near
  have eq : (7*slope true-1)*(p:ℝ)-(q:ℝ)= -7*d := by dsimp [d];linear_combination -sr
  have roundeq : round ((7*slope true-1)*(p:ℝ))=(q:ℤ) := by
    apply round_eq_iff.mpr
    push_cast
    constructor <;> linarith
  change (round ((7*slope true-1)*(p:ℝ))).toNat=q
  rw [roundeq];simp

theorem lower_ge_threshold (m : ℕ) : 22≤ lowerNeighborAtAddTwo m ↔ 5≤ m := by
  constructor
  · intro h
    by_contra! small
    interval_cases m <;> norm_num [lowerNeighborAtAddTwo,Nat.fib] at h
  · intro large
    have f:=fib_mono (show 7≤ m+2 by omega)
    have g:=fib_mono large
    change 22≤2*fib (m+2)+fib m
    rw [show fib 7=13 by decide] at f
    rw [show fib 5=5 by decide] at g
    omega

theorem third_pair_iff_prime_approximation :
    (∃ m : ℕ,6< m+2 ∧ (lowerNeighborAtAddTwo m).Prime ∧ (lucasFibonacciSum (m+2)).Prime) ↔
      ∃ p : ℕ,22≤ p ∧ p.Prime ∧ score true p<2 ∧ (companion p).Prime := by
  constructor
  · rintro ⟨m,old,lp,up⟩
    have ge:=(lower_ge_threshold m).mpr (by omega)
    exact ⟨_,ge,lp,(score_at_prime true lp ge).mp (Or.inr ⟨m,rfl⟩),by rwa [recover_companion ge]⟩
  · rintro ⟨p,big,pr,small,pq⟩
    have hit : IsLowerNeighborValue p := (score_at_prime true pr big).mpr small
    rcases hit with eq|⟨m,eq⟩
    · omega
    · subst p
      have ge:=(lower_ge_threshold m).mp big
      exact ⟨m,by omega,pr,recover_companion big ▸ pq⟩

#print axioms third_pair_iff_prime_approximation
end Arxiv.«2211.10788».PrimeApproximation
