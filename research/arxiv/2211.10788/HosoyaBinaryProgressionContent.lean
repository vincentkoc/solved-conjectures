import HosoyaBinaryFactorClasses

/-! The precise content of each upper Hosoya progression and the realization
of every signed constant factor allowed by that content. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

/-- The fixed divisors of the sequence on this progression are determined by
the initial upper value and the Fibonacci number of the step. -/
theorem progression_content (r d m : ℕ) :
    (∀ n, m∣lucasFibonacciSum (r+d*n)) ↔ m∣(lucasFibonacciSum r).gcd (Nat.fib d) := by
  constructor
  · intro allHit
    have first : m∣lucasFibonacciSum r := by simpa using allHit 0
    have pos : 0<lucasFibonacciSum r := by
      have h := Nat.fib_pos.mpr (by omega : 0<r+2)
      unfold lucasFibonacciSum; omega
    let : NeZero m := ⟨fun z => pos.ne' (by simpa [z] using first)⟩
    have next := (lucasFibonacciSum_dvd_after_hit_iff first d 1).mp (allHit 1)
    exact Nat.dvd_gcd first (by simpa using (fibonacciStepRank_dvd_iff m d 1).mp next)
  · intro h n
    exact (lucasFibonacciSum_dvd_shift_iff ((h.trans (Nat.gcd_dvd_right ..)).trans
      (Nat.fib_dvd _ _ (dvd_mul_right d n)))).mpr (h.trans (Nat.gcd_dvd_left ..))

private theorem progression_binary (r d : ℕ) : Binary (fun n => lucasFibonacciSum (r+d*n)) := by
  have ph : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  have ps : conjugate^2=conjugate+1 := by unfold conjugate; linear_combination ph
  have det : phi*conjugate= -1 := by unfold conjugate; linear_combination -ph
  have trace (j : ℕ) : ∃ q : ℚ, phi^j+conjugate^j=(q:Golden) := by
    induction j using Nat.twoStepInduction with
    | zero => exact ⟨2,by norm_num⟩
    | one => exact ⟨1,by simp [conjugate]⟩
    | more k h0 h1 =>
      obtain ⟨u,hu⟩ := h0
      obtain ⟨v,hv⟩ := h1
      refine ⟨v+u,?_⟩
      push_cast; rw [←hu,←hv]
      simp only [pow_add,pow_one]
      linear_combination phi^k*ph+conjugate^k*ps
  obtain ⟨t,ht⟩ := trace d
  let s : ℚ := -((-1)^d)
  have hs : (s:Golden)= -(phi^d*conjugate^d) := by simp [s,←mul_pow,det]
  refine ⟨t,s,?_⟩
  intro n
  change ((lucasFibonacciSum (r+d*(n+2)):ℤ):ℚ)=_
  apply (algebraMap ℚ Golden).injective
  simp only [map_add,map_mul,Int.cast_natCast,map_natCast]
  change (lucasFibonacciSum (r+d*(n+2)):Golden)=(t:Golden)*(lucasFibonacciSum (r+d*(n+1)):Golden)+(s:Golden)*(lucasFibonacciSum (r+d*n):Golden)
  rw [binet_progression,binet_progression,binet_progression,←ht,hs]
  simp only [pow_add,pow_one]; ring

private theorem binary_twist {f : ℕ → ℤ} (hf : Binary f) (ε : ℤ) :
    Binary (fun n => f n*ε^n) := by
  obtain ⟨t,s,h⟩ := hf
  refine ⟨t*(ε:ℚ),s*(ε:ℚ)^2,fun n => ?_⟩
  push_cast
  simp only [pow_add,pow_one]
  linear_combination (ε:ℚ)^n*(ε:ℚ)^2*h n

theorem signed_binary (c ε : ℤ) : Binary (fun n => c*ε^n) :=
  binary_twist (show Binary (fun _ => c) from ⟨1,0,fun n => by simp⟩) ε

/-- For either choice of sign ratio, a fixed signed factor occurs with an
integer binary cofactor exactly when its magnitude divides the progression content. -/
theorem signed_factor_iff (r d : ℕ) (c ε : ℤ) (he : ε=1 ∨ ε= -1) :
    (∃ g : ℕ → ℤ, Binary g ∧ ∀ n, (c*ε^n)*g n=(lucasFibonacciSum (r+d*n):ℤ)) ↔
      c.natAbs∣(lucasFibonacciSum r).gcd (Nat.fib d) := by
  rw [←progression_content]
  constructor
  · rintro ⟨g,_,prod⟩ n
    have div : c∣(lucasFibonacciSum (r+d*n):ℤ) := ⟨ε^n*g n,by rw [←prod,mul_assoc]⟩
    simpa using Int.natAbs_dvd_natAbs.mpr div
  · intro allHit
    have dvd (n : ℕ) : c∣(lucasFibonacciSum (r+d*n):ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using allHit n)
    choose b hb using dvd
    have c0 : c≠0 := by
      intro z
      have h := hb 0
      simp [z] at h
      have hp := Nat.fib_pos.mpr (by omega : 0<r+2)
      unfold lucasFibonacciSum at h
      omega
    obtain ⟨t,s,h⟩ := progression_binary r d
    have base : Binary b := by
      refine ⟨t,s,fun n => ?_⟩
      apply mul_left_cancel₀ (show (c:ℚ)≠0 by exact_mod_cast c0)
      have cc (j : ℕ) : (lucasFibonacciSum (r+d*j):ℚ)=(c:ℚ)*(b j:ℚ) := by exact_mod_cast hb j
      have e := h n
      change ((lucasFibonacciSum (r+d*(n+2)):ℤ):ℚ)=t*((lucasFibonacciSum (r+d*(n+1)):ℤ):ℚ)+s*((lucasFibonacciSum (r+d*n):ℤ):ℚ) at e
      push_cast at e
      rw [cc,cc,cc] at e
      linear_combination e
    refine ⟨_,binary_twist base ε,fun n => ?_⟩
    have unit : ε^n*ε^n=1 := by rw [←mul_pow]; rcases he with h|h <;> simp [h]
    rw [hb n]
    change c*ε^n*(b n*ε^n)=c*b n
    linear_combination c*b n*unit

#print axioms progression_content
#print axioms signed_binary
#print axioms signed_factor_iff
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
