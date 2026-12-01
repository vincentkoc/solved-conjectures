import HosoyaFibonacciFactorialMass
import HosoyaComplementaryFactors

/-! A uniform logarithmic budget for every set of primes and every selection of
sites in a dyadic parameter interval on either Hosoya progression. -/

namespace Arxiv.«2211.10788».SparseFactors
open Finset Real FactorMass

private theorem value_pos {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f) (n : ℕ) : 0 < f n := by
  by_contra! h
  have z : f n=0 := by omega
  have lo := bounds.lower n
  simp [z] at lo

private theorem log_value_upper {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f) (n : ℕ) :
    log (f n) ≤ ((n+3:ℕ):ℝ)*log 2 := by
  have high := log_le_log (by exact_mod_cast value_pos bounds n : 0<(f n:ℝ))
    (by exact_mod_cast bounds.upper n : (f n:ℝ)≤(2:ℝ)^(n+3))
  simpa only [log_pow] using high

private theorem log_value_lower {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f) (n : ℕ) :
    (n:ℝ)*log 2 ≤ 2*log (f n) := by
  have low := log_le_log (by positivity : 0<(2:ℝ)^n)
    (by exact_mod_cast bounds.lower n : (2:ℝ)^n≤(f n:ℝ)^2)
  simpa only [log_pow,Nat.cast_ofNat] using low

/-- One maximal site and the Fibonacci gap factorial suffice even when the sites
are selected after factoring every term, and when the progression varies. -/
theorem single_prime_budget {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d a L p : ℕ} (hd : 0<d) (T : Finset ℕ) (inside : T⊆Ico a (a+L)) :
    (∑ t∈T, ((f (r+d*t)).factorization p:ℝ)*log p) ≤
      ((r+d*(a+L)+3:ℕ)+3*(d:ℝ)*L)*log 2 := by
  classical
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rcases T.eq_empty_or_nonempty with rfl|ne
    · simp only [sum_empty];positivity
    obtain ⟨i,hi,maximum⟩ := exists_max_image T (fun t => (f (r+d*t)).factorization p) ne
    have orders := window_orders bounds T hd inside maximum
    have small : (∑ j∈Ico 1 L, (Nat.fib (d*j)).factorization p) ≤
        ∑ j∈Ico 1 (L+1), (Nat.fib (d*j)).factorization p :=
      sum_le_sum_of_subset_of_nonneg (fun j h => mem_Ico.mpr ⟨(mem_Ico.mp h).1,by have := (mem_Ico.mp h).2;omega⟩) (by simp)
    have cap := orders.trans (Nat.add_le_add_left small _)
    have stop : r+d*i+3 ≤ r+d*(a+L)+3 := by
      have hi' := (mem_Ico.mp (inside hi)).2.le
      gcongr
    have one := (logPart_le {p} (f (r+d*i))).trans ((log_value_upper bounds _).trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr stop) (by positivity)))
    simp only [logPart,sum_singleton] at one
    have costs := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr cap) (log_natCast_nonneg p)
    rw [←sum_mul]
    push_cast at costs
    have gaps := fibonacci_log_budget (p:=p) hd L
    push_cast at gaps
    linarith only [costs,one,gaps]
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.cast_zero,zero_mul,sum_const_zero]
    positivity

/-- Normalize the total budget by the size of the smallest index in the interval. -/
theorem interval_share_budget {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d a L C : ℕ} (hd : 0<d) (np : 0<r+d*a) (T S : Finset ℕ) (inside : T⊆Ico a (a+L))
    (cap : r+d*(a+L)+3+3*(d*L) ≤ C*(r+d*a)) :
    (∑ t∈T, share S (f (r+d*t))) ≤ (2*(C:ℝ))*(S.card:ℝ) := by
  let n := r+d*a
  have lpos : 0<log (2:ℝ) := log_pos (by norm_num)
  have per (p : ℕ) := single_prime_budget (p:=p) (r:=r) bounds hd T inside
  have high (p : ℕ) :
      (∑ t∈T, ((f (r+d*t)).factorization p:ℝ)*log p) ≤ ((C:ℝ)*(n:ℝ))*log 2 := by
    apply (per p).trans
    apply mul_le_mul_of_nonneg_right _ lpos.le
    exact_mod_cast (show r+d*(a+L)+3+3*d*L≤C*n by simpa [n,Nat.mul_assoc] using cap)
  have sumHigh := sum_le_sum (s:=S) fun p _ => high p
  rw [sum_comm] at sumHigh
  simp only [sum_const,nsmul_eq_mul] at sumHigh
  have scale (t : ℕ) (ht : t∈T) :
      ((n:ℝ)*log 2)*share S (f (r+d*t)) ≤ 2*logPart S (f (r+d*t)) := by
    have idx : n≤r+d*t := Nat.add_le_add_left (Nat.mul_le_mul_left d (mem_Ico.mp (inside ht)).1) _
    have lo := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr idx) lpos.le).trans (log_value_lower bounds _)
    have pos : 0<(n:ℝ)*log 2 := mul_pos (by exact_mod_cast np) lpos
    have lg : 0<log (f (r+d*t)) := by linarith
    have h := mul_le_mul_of_nonneg_right lo (share_bounds S (f (r+d*t))).1
    rw [show 2*log (f (r+d*t))*share S (f (r+d*t))=2*logPart S (f (r+d*t)) by
      unfold share;field_simp] at h
    exact h
  have sumLow := sum_le_sum scale
  rw [←mul_sum,←mul_sum] at sumLow
  change (∑ t∈T, logPart S (f (r+d*t))) ≤ _ at sumHigh
  apply le_of_mul_le_mul_left (a:=(n:ℝ)*log 2) _ (mul_pos (by exact_mod_cast np) lpos)
  linarith only [sumLow,sumHigh,
    show (S.card:ℝ)*((C:ℝ)*(n:ℝ)*log 2)*2=((n:ℝ)*log 2)*((2*(C:ℝ))*(S.card:ℝ)) by ring]

/-- For any selection in [N,2N), the total share of its logarithms supported by
a set of primes is at most sixteen times the cardinality of that set. -/
theorem dyadic_share_budget {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d N : ℕ} (hd : 0<d) (hn : 0<N) (T S : Finset ℕ) (inside : T⊆Ico N (N+N)) :
    (∑ t∈T, share S (f (r+d*t))) ≤ 16*(S.card:ℝ) := by
  have dn := Nat.mul_pos hd hn
  have np : 0<r+d*N := by omega
  have budget := interval_share_budget (C:=8) bounds hd np T S inside (by rw [Nat.mul_add];omega)
  simpa only [Nat.cast_ofNat,show (2:ℝ)*8=16 by norm_num] using budget

#print axioms single_prime_budget
#print axioms interval_share_budget
#print axioms dyadic_share_budget

end Arxiv.«2211.10788».SparseFactors
