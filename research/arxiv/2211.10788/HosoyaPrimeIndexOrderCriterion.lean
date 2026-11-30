import HosoyaTargetTraceOrder

/-! The two torus orders determine recurring divisibility at almost-prime indices. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open DicksonDivisors
open scoped ArithmeticFunction.Omega
open ArithmeticFunction

noncomputable abbrev targetOrder (p : ℕ) [Fact p.Prime] := traceOrder (27/11 : ZMod p)

theorem upper_occurs_iff_order_dvd {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    (∃ n, p ∣ lucasFibonacciSum n) ↔ targetOrder p ∣ fibonacciStepRank p 1 :=
  (upper_prime_divisor_iff h5 h11).trans (traceOrder_dvd_iff _ _).symm

theorem order_quotient_at_hit {p n : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11)
    (hit : p ∣ lucasFibonacciSum n) :
    fibonacciStepRank p 1 / targetOrder p = n.gcd (fibonacciStepRank p 1) := by
  have eq := traceOrder_D (-3:ZMod p) n
  rw [target_trace_at_hit h11 hit,source_trace_order h5] at eq
  have dv := Nat.gcd_dvd_right n (fibonacciStepRank p 1)
  have prod := Nat.div_mul_cancel dv
  rw [←eq] at prod
  exact Nat.div_eq_of_eq_mul_left (traceOrder_pos (27/11:ZMod p)) (by simpa only [mul_comm] using prod.symm)

theorem recurring_iff_orders {p k : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    Recurring p k ↔ targetOrder p ∣ fibonacciStepRank p 1 ∧
      Ω (fibonacciStepRank p 1 / targetOrder p) < k := by
  constructor
  · intro h
    obtain ⟨n,_,_,hit⟩ := h 0
    exact ⟨(upper_occurs_iff_order_dvd h5 h11).mp ⟨n,hit⟩,
      (order_quotient_at_hit h5 h11 hit).symm ▸ (recurring_at_hit hit).mp h⟩
  · rintro ⟨dv,budget⟩
    obtain ⟨n,hit⟩ := (upper_occurs_iff_order_dvd h5 h11).mpr dv
    exact (recurring_at_hit hit).mpr ((order_quotient_at_hit h5 h11 hit) ▸ budget)

/-- Recurrence on prime indices is equality of the two torus orders. -/
theorem prime_index_recurrence_iff {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    (∀ B : ℕ, ∃ n > B, n.Prime ∧ p ∣ lucasFibonacciSum n) ↔
    targetOrder p = fibonacciStepRank p 1 := by
  simp only [← Nat.isAlmostPrime_one_iff]
  change Recurring p 1 ↔ _
  rw [recurring_iff_orders h5 h11]
  have z := index_rank_pos p
  have o := traceOrder_pos (27/11:ZMod p)
  change 0 < targetOrder p at o
  constructor
  · rintro ⟨dv,small⟩
    have qp := Nat.div_pos (Nat.le_of_dvd z dv) o
    have eq : Ω (fibonacciStepRank p 1 / targetOrder p)=0 := by omega
    have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp eq).resolve_left qp.ne'
    have mult := Nat.div_mul_cancel dv
    simpa only [one,one_mul] using mult
  · intro eq
    rw [eq,Nat.div_self z]
    simp

/-- A hit of exact factor weight that has no arbitrarily large companions must be at
the order quotient itself. It is the only hit of that weight. -/
theorem isolated_index_eq_quotient {p n k : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11)
    (hit : p ∣ lucasFibonacciSum n) (wt : Nat.IsAlmostPrime k n) (iso : ¬ Recurring p k) :
    n = fibonacciStepRank p 1 / targetOrder p := by
  rw [order_quotient_at_hit h5 h11 hit,Nat.gcd_eq_left ((isolated_iff hit wt).mp iso)]

#print axioms upper_occurs_iff_order_dvd
#print axioms order_quotient_at_hit
#print axioms recurring_iff_orders
#print axioms prime_index_recurrence_iff
#print axioms isolated_index_eq_quotient
end Arxiv.«2211.10788».AlmostPrimeSupport
