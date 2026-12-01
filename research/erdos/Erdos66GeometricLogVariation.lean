import FormalConjectures.ErdosProblems.«66»
import Mathlib.Analysis.SpecificLimits.Normed

/-! A uniform weighted estimate for replacing log n by log N. The
small-index error telescopes in square-root increments. -/

open Filter Finset Real

namespace Erdos66GeometricLogVariation

noncomputable def edge (N n : ℕ) : ℝ :=
  if n=0 then N else if n≤N then 4*sqrt N*(sqrt n-sqrt (n-1:ℕ)) else 0

theorem small_log {N n : ℕ} (hn : 0<n) (h : n≤N) :
    log N-log n ≤ 4*sqrt N*(sqrt n-sqrt (n-1:ℕ)) := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have Np : (0:ℝ)<N := by exact_mod_cast hn.trans_le h
  have q := div_pos Np np
  have a := log_le_sub_one_of_pos (sqrt_pos.2 q)
  rw [log_sqrt q.le,log_div Np.ne' np.ne',sqrt_div Np.le] at a
  have sn := sqrt_pos.2 np
  have prev : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have sq := sq_sqrt (Nat.cast_nonneg (n-1))
  rw [prev] at sq
  have e : 1 ≤ 2*sqrt n*(sqrt n-sqrt (n-1:ℕ)) := by
    rw [prev]
    nlinarith only [sq,sq_sqrt np.le,sq_nonneg (sqrt n-sqrt ((n:ℝ)-1))]
  have b : 1/sqrt n ≤ 2*(sqrt n-sqrt (n-1:ℕ)) := (div_le_iff₀ sn).mpr (by linarith)
  have t := mul_le_mul_of_nonneg_left b (sqrt_nonneg (N:ℝ))
  rw [←mul_div_assoc,mul_one] at t
  linarith only [a,t]

theorem pointwise {N : ℕ} (hN : 0<N) (n : ℕ) {r : ℝ} (hr : 0≤r) (lt : r<1) :
    |log n-log N| * r^n ≤ edge N n + (n:ℝ)*r^n/N := by
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  have qn : 0≤r^n := pow_nonneg hr _
  by_cases zero : n=0
  · subst n
    simpa [edge,abs_of_nonneg (log_nonneg (by exact_mod_cast hN : (1:ℝ)≤N))] using
      (show log (N:ℝ)≤N by linarith only [log_le_sub_one_of_pos Np])
  · have np : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero zero
    by_cases h : n≤N
    · have l := log_le_log np (by exact_mod_cast h : (n:ℝ)≤N)
      rw [abs_of_nonpos (sub_nonpos.mpr l),edge,if_neg zero,if_pos h]
      have g := mul_le_of_le_one_right (sub_nonneg.mpr l) (pow_le_one₀ hr lt.le (n:=n))
      have e := small_log (Nat.pos_of_ne_zero zero) h
      have p : 0≤(n:ℝ)*r^n/N := by positivity
      linarith
    · have l := log_le_log Np (show (N:ℝ)≤n by exact_mod_cast (by omega : N≤n))
      rw [abs_of_nonneg (sub_nonneg.mpr l),edge,if_neg zero,if_neg h,zero_add]
      have e := log_le_sub_one_of_pos (div_pos np Np)
      rw [log_div np.ne' Np.ne'] at e
      calc
        _ ≤ ((n:ℝ)/N)*r^n := mul_le_mul_of_nonneg_right (by linarith) qn
        _ = _ := by ring

theorem edge_sum (N : ℕ) : ∑' n,edge N n=5*(N:ℝ) := by
  rw [tsum_eq_sum (s:=range (N+1)) (fun n hn => by
    have q : ¬ n<N+1 := fun h => hn (mem_range.mpr h)
    have ng : N<n := by omega
    simp [edge,show n≠0 by omega,ng.not_ge])]
  rw [sum_range_succ']
  have inc (K : ℕ) : (∑ n∈range K,(sqrt (n+1:ℕ)-sqrt n))=sqrt K := by
    induction K with
    | zero => simp
    | succ i hi => rw [sum_range_succ,hi];ring
  have main : (∑ n∈range N,edge N (n+1))=4*sqrt N*sqrt N := by
    calc
      _ = (4*sqrt N)*(∑ n∈range N,(sqrt (n+1:ℕ)-sqrt n)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        have le : n+1≤N := mem_range.mp hn
        simp [edge,le]
      _ = _ := by rw [inc]
  rw [main]
  rw [show edge N 0=(N:ℝ) by simp [edge]]
  nlinarith only [sq_sqrt (Nat.cast_nonneg N)]

end Erdos66GeometricLogVariation
