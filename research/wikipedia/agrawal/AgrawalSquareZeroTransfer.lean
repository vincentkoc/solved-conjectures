import AgrawalPrimeBinomialResidues

open Finset
namespace AgrawalConjecture.HarmonicPeriods

variable {R : Type*} [CommRing R]

theorem binomial_defect {p : ℕ} [Fact p.Prime] (odd : Odd p) (x : R) :
    (x-1)^p = x^p-1 + (p : R) * ∑ i ∈ range (p-1),
      (coefficient p (i+1) : R)*x^(i+1) := by
  have hp := (Fact.out : p.Prime)
  have pos := hp.pos
  have pred : p-1+1=p := by omega
  rw [sub_eq_add_neg x 1,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
  have insert : (∑ i ∈ range p, x^i*(-1 : R)^(p-i)*(p.choose i : R)) =
      (∑ i ∈ range (p-1), x^(i+1)*(-1 : R)^(p-(i+1))*(p.choose (i+1) : R))-1 := by
    conv_lhs => enter [1,1]; rw [←pred]
    rw [sum_range_succ']
    simp [odd.neg_one_pow,sub_eq_add_neg]
  rw [insert,mul_sum]
  have inner : (∑ i ∈ range (p-1), x^(i+1)*(-1 : R)^(p-(i+1))*(p.choose (i+1) : R)) =
      ∑ i ∈ range (p-1), (p:R)*((coefficient p (i+1) : R)*x^(i+1)) := by
    apply sum_congr rfl
    intro i hi
    have dvd := hp.dvd_choose_self (Nat.succ_ne_zero i) (show i+1<p by
      have := mem_range.mp hi; omega)
    have eq := congrArg (Nat.cast : ℕ → R) (Nat.mul_div_cancel' dvd)
    simp only [Nat.cast_mul] at eq
    simp only [coefficient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    linear_combination x^(i+1)*(-1 : R)^(p-(i+1))*eq.symm
  rw [inner]
  ring

private theorem shift_nilpotent (x d : R) (sq : d^2=0) (k : ℕ) :
    (x+d)^(k+1) = x^(k+1)+(k+1 : ℕ)*x^k*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+d) (k+1),ih]
    push_cast
    rw [pow_succ x (k+1), pow_succ x k]
    linear_combination (k+1)*x^k*sq

theorem lift_equal_powers {a b : R} {p n : ℕ} (pos : 0 < p) (hn : p ∣ n)
    (square : (p:R)^2 = 0) (hd : (p:R) ∣ a-b) : a^n=b^n := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨m,rfl⟩ := hn
  rw [pow_mul,pow_mul]
  congr 1
  have hd2 : ((p:R)*c)^2=0 := by rw [mul_pow,square,zero_mul]
  have id := shift_nilpotent b ((p:R)*c) hd2 (p-1)
  rw [show p-1+1=p by omega,show b+(p:R)*c=a by linear_combination -hc] at id
  rw [id]
  linear_combination b^(p-1)*c*square

#print axioms AgrawalConjecture.HarmonicPeriods.binomial_defect
#print axioms AgrawalConjecture.HarmonicPeriods.lift_equal_powers
end AgrawalConjecture.HarmonicPeriods
