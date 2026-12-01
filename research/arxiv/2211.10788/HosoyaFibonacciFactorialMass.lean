import HosoyaSharpFibonacciOrders
import HosoyaFactorMassIntervals
import Mathlib.Data.Nat.Choose.Factorization

/-! Summing the orders on square-rank multiples costs one factorial. -/

namespace Arxiv.«2211.10788».SparseFactors

open Finset Real

private theorem sum_multiples {h : ℕ} (hh : 0<h) (L : ℕ) (w : ℕ → ℕ) :
    (∑ j∈Ico 1 (L+1), if h∣j then w (j/h) else 0) = ∑ k∈Ico 1 (L/h+1), w k := by
  classical
  have eq : (Ico 1 (L+1)).filter (fun j => h∣j) = (Ico 1 (L/h+1)).image (h*·) := by
    ext j
    constructor
    · intro hj
      obtain ⟨inside,k,rfl⟩ := mem_filter.mp hj
      have pos := (mem_Ico.mp inside).1
      have ub := (mem_Ico.mp inside).2
      have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by simp_all)
      exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨kpos,Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hh).mpr (by simpa [Nat.mul_comm] using Nat.le_of_lt_succ ub))⟩,rfl⟩
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have kpos := (mem_Ico.mp hk).1
      have ub := (Nat.le_div_iff_mul_le hh).mp (Nat.le_of_lt_succ (mem_Ico.mp hk).2)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hh kpos,by simpa [Nat.mul_comm] using Nat.lt_succ_of_le ub⟩,dvd_mul_right ..⟩
  rw [←sum_filter,eq,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hh e)]
  simp [Nat.mul_div_cancel_left _ hh]

private theorem factorial_budget {p : ℕ} (hp : p.Prime) (K : ℕ) :
    (∑ k∈Ico 1 (K+1), k.factorization p) ≤ K := by
  have cap := (Nat.factorization_factorial_le_div_pred hp K).trans (Nat.div_le_self ..)
  have nz (k : ℕ) (hk : k∈Ico 1 (K+1)) : k≠0 := (show 0<k from (mem_Ico.mp hk).1).ne'
  rw [←prod_Ico_id_eq_factorial,Nat.factorization_prod_apply nz] at cap
  exact cap

theorem fibonacci_order_budget {p d : ℕ} [Fact p.Prime] (hd : 0<d) (L : ℕ) :
    let r := fibonacciStepRank p d
    let e := fibonacciStepRank (p^2) d
    let a := (Nat.fib (d*e)).factorization p
    (∑ j∈Ico 1 (L+1), (Nat.fib (d*j)).factorization p) ≤ L/r + L/e*(a+1) := by
  let r := fibonacciStepRank p d
  let e := fibonacciStepRank (p^2) d
  let a := (Nat.fib (d*e)).factorization p
  have first := sum_multiples (rank_specification p d).1 L (fun _ => 1)
  have more := sum_multiples (rank_specification (p^2) d).1 L (fun k => a+k.factorization p)
  have ub := sum_le_sum (s:=Ico 1 (L+1)) fun j hj => step_order_bound (p:=p) hd (mem_Ico.mp hj).1
  change (∑ j∈Ico 1 (L+1), (Nat.fib (d*j)).factorization p) ≤
    ∑ j∈Ico 1 (L+1), ((if r∣j then 1 else 0)+(if e∣j then a+(j/e).factorization p else 0)) at ub
  rw [sum_add_distrib,first,more,sum_add_distrib] at ub
  simp only [sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at ub
  change _ ≤ L/r+(L/e*a+∑ k∈Ico 1 (L/e+1), k.factorization p) at ub
  have cost := factorial_budget (Fact.out : p.Prime) (L/e)
  change _ ≤ L/r+L/e*(a+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem local_height {p d : ℕ} [Fact p.Prime] (hd : 0<d)
    {e : ℕ} (he : 0<e) :
    ((Nat.fib (d*e)).factorization p:ℝ)*log p ≤ (d:ℝ)*e*log 2 := by
  have h := FactorMass.logPart_le {p} (Nat.fib (d*e))
  simp only [FactorMass.logPart,sum_singleton] at h
  have pos := Nat.fib_pos.mpr (Nat.mul_pos hd he)
  have upper := log_le_log (by exact_mod_cast pos : 0<(Nat.fib (d*e):ℝ))
    (by exact_mod_cast fib_le_two_pow (d*e) : (Nat.fib (d*e):ℝ)≤(2:ℝ)^(d*e))
  simpa only [log_pow,Nat.cast_mul] using h.trans upper

/-- No prime contributes more than a linear logarithmic budget to all the
Fibonacci gaps on a positive step, uniformly even in the choice of the prime. -/
theorem fibonacci_log_budget {p d : ℕ} [Fact p.Prime] (hd : 0<d) (L : ℕ) :
    ((∑ j∈Ico 1 (L+1), (Nat.fib (d*j)).factorization p : ℕ):ℝ)*log p ≤
      3*(d:ℝ)*L*log 2 := by
  let r := fibonacciStepRank p d
  let e := fibonacciStepRank (p^2) d
  let a := (Nat.fib (d*e)).factorization p
  have hp : p.Prime := Fact.out
  have hr := rank_specification p d
  have he := rank_specification (p^2) d
  have lpos := log_natCast_nonneg p
  have one (k : ℕ) (hk : 0<k) (hit : p∣Nat.fib (d*k)) : log p ≤ (d:ℝ)*k*log 2 := by
    have v : 1≤(Nat.fib (d*k)).factorization p := (hp.pow_dvd_iff_le_factorization
      (Nat.fib_pos.mpr (Nat.mul_pos hd hk)).ne').mp (by simpa using hit)
    exact (show log p≤((Nat.fib (d*k)).factorization p:ℝ)*log p by
      simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤_ by exact_mod_cast v) lpos).trans (local_height hd hk)
  have part {k : ℕ} (x : ℝ) (bound : x ≤ (d:ℝ)*k*log 2) :
      ((L/k:ℕ):ℝ)*x ≤ (d:ℝ)*L*log 2 := by
    have q : ((L/k:ℕ):ℝ)*k ≤ L := by exact_mod_cast Nat.div_mul_le_self L k
    calc
      _ ≤ ((L/k:ℕ):ℝ)*((d:ℝ)*k*log 2) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
      _ = (d*log 2)*(((L/k:ℕ):ℝ)*k) := by ring
      _ ≤ (d*log 2)*L := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := by ring
  have R := part (k:=r) _ (one r hr.1 hr.2)
  have E := part (k:=e) _ (one e he.1 ((dvd_pow_self p (by decide : 2≠0)).trans he.2))
  have A := part (k:=e) _ (local_height (p:=p) hd he.1)
  have order := fibonacci_order_budget (p:=p) hd L
  change _≤ L/r+L/e*(a+1) at order
  have w := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr order) lpos
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at w
  change ((L/e:ℕ):ℝ)*((a:ℝ)*log p)≤_ at A
  linarith only [w,R,E,A]

#print axioms fibonacci_order_budget
#print axioms fibonacci_log_budget

end Arxiv.«2211.10788».SparseFactors
