import SierpinskiSmallModulusBias

/-! # Counts for a fixed reduced residual numerator -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset

private theorem filter_count {A t : ℕ} (modulus : t=3 ∨ t=4) (cop : t.Coprime A)
    (ha : A ≠ 0) (rA : A%t=5%t) :
    (2:ℤ)*(eligible A t).card=((A^2).divisors.card:ℤ)+(if t=3 then 1 else -1)*bias A t := by
  let D := (A^2).divisors
  have h : ∑ d ∈ D, (if t ∣ A+d then (2:ℤ) else 0)=
      ∑ d ∈ D, (1+(if t=3 then 1 else -1)*smallCharacter t modulus d) := by
    apply sum_congr rfl
    intro d hd
    exact residue_indicator modulus ((cop.pow_right 2).coprime_dvd_right (Nat.mem_divisors.mp hd).1) rA
  rw [sum_add_distrib,←mul_sum] at h
  simp only [←sum_filter,sum_const,nsmul_eq_mul] at h
  change (↑(eligible A t).card:ℤ)*2=(D.card:ℤ)*1+_ at h
  rw [divisor_bias modulus cop ha] at h
  linarith

/-- The exact signed character correction is positive for residual numerator
three and negative for four. -/
theorem three_four_count {n x t : ℕ} (hn : 0 < n) (hx : 0 < x) (residue : 5*x=n+t)
    (modulus : t=3 ∨ t=4) (cop : t.Coprime (n*x)) (rA : (n*x)%t=5%t) :
    (4:ℤ)*(tails n x).ncard=(((n*x)^2).divisors.card:ℤ)+
      (if t=3 then 1 else -1)*bias (n*x) t := by
  have ht : 0 < t := by rcases modulus with rfl|rfl <;> decide
  rw [exact_tail_count hn hx ht residue cop]
  have pair := twice_lower (Nat.mul_pos hn hx) cop
  have no : ¬t ∣ 2*(n*x) := by
    intro h
    have : t ∣ 2 := cop.dvd_of_dvd_mul_right h
    rcases modulus with rfl|rfl <;> omega
  simp only [if_neg no,Nat.add_zero] at pair
  have eq : (2:ℤ)*(lowerDivisors (n*x) t).card=(eligible (n*x) t).card := by exact_mod_cast pair
  have counts := filter_count modulus cop (Nat.mul_pos hn hx).ne' rA
  linarith

theorem one_two_count {n x t : ℕ} (hn : 0 < n) (hx : 0 < x) (residue : 5*x=n+t)
    (modulus : t=1 ∨ t=2) (cop : t.Coprime (n*x)) :
    2*(tails n x).ncard=((n*x)^2).divisors.card+1 := by
  have ht : 0 < t := by rcases modulus with rfl|rfl <;> decide
  rw [exact_tail_count hn hx ht residue cop,twice_lower (Nat.mul_pos hn hx) cop]
  have all : eligible (n*x) t=((n*x)^2).divisors := by
    apply filter_true_of_mem
    intro d hd
    rcases modulus with rfl|rfl
    · exact one_dvd _
    · have cp := (cop.pow_right 2).coprime_dvd_right (Nat.mem_divisors.mp hd).1
      have a := Nat.coprime_two_left.mp cop
      have b := Nat.coprime_two_left.mp cp
      exact (a.add_odd b).two_dvd
  have diag : t ∣ 2*(n*x) := by rcases modulus with rfl|rfl <;> simp
  rw [all,if_pos diag]

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.three_four_count
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.one_two_count
