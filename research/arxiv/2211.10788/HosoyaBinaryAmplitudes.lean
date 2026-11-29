import HosoyaElevenAdicRatio
import FormalConjectures.Arxiv.«2211.10788».LucasFibonacciSumPrimes

/-! The ratio of the Binet coefficients at every offset has odd valuation over eleven. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

def conjugate : Golden := 1-phi
def plusAmp (r : ℕ) : Golden := (3+phi)*phi^r/(phi-conjugate)
def minusAmp (r : ℕ) : Golden := -((3+conjugate)*conjugate^r/(phi-conjugate))

private theorem phi_eq : phi^2=phi+1 := by
  simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
private theorem conj_eq : conjugate^2=conjugate+1 := by unfold conjugate; linear_combination phi_eq
private theorem phi_ne : phi≠0 := fun h => by simpa [h] using phi_eq
private theorem conj_ne : conjugate≠0 := fun h => by simpa [h] using conj_eq
private theorem sep : phi-conjugate≠0 := by
  intro h
  unfold conjugate at h
  have z : (5:Golden)=0 := by linear_combination (2*phi-1)*h-4*phi_eq
  exact (by norm_num : (5:Golden)≠0) z

theorem binet_pair (n : ℕ) : (lucasFibonacciSum n : Golden)=plusAmp n + minusAmp n := by
  unfold plusAmp minusAmp
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show lucasFibonacciSum 0=1 by decide]
    push_cast
    field_simp [sep]; ring
  | one =>
    rw [show lucasFibonacciSum 1=4 by decide]
    push_cast
    field_simp [sep]
    unfold conjugate; ring
  | more n h0 h1 =>
    rw [lucas_fibonacci_sum_recurrence,Nat.cast_add,h0,h1]
    have step (x : Golden) (h : x^2=x+1) : x^(n+2)=x^(n+1)+x^n := by
      rw [pow_add,h,pow_succ]; ring
    rw [step phi phi_eq,step conjugate conj_eq]
    ring

theorem binet_progression (r d n : ℕ) :
    (lucasFibonacciSum (r+d*n) : Golden) =
      plusAmp r*(phi^d)^n+minusAmp r*(conjugate^d)^n := by
  rw [binet_pair]
  simp only [plusAmp,minusAmp,pow_add,pow_mul]
  ring

private theorem neg_amplitude_ratio (r : ℕ) :
    -(plusAmp r/minusAmp r) = B/A^r := by
  have ae : A*phi=conjugate := by unfold A conjugate; linear_combination phi_eq
  have a0 : A≠0 := fun e => conj_ne (by simp [←ae,e])
  have coeff : B*(3+conjugate)=3+phi := by
    unfold B conjugate
    linear_combination -7/11*phi_eq
  have nz : 3+conjugate≠0 := by
    intro e
    have h : (11:Golden)=0 := by unfold conjugate at e; linear_combination phi_eq+(phi+3)*e
    exact (by norm_num : (11:Golden)≠0) h
  unfold plusAmp minusAmp
  rw [←coeff]
  field_simp [a0,phi_ne,conj_ne,nz,sep]
  rw [←ae,mul_pow]
  ring

theorem nonsquare_amplitudes (r : ℕ) : ¬∃ z : Golden, z^2= -(plusAmp r/minusAmp r) := by
  rintro ⟨z,hz⟩
  rw [neg_amplitude_ratio] at hz
  have a0 : A≠0 := by obtain ⟨f,h,-⟩ := place_eleven; exact fun e => h (by simp [e])
  have eq : (z*A^r)^2=A^r*B^1 := by rw [mul_pow,hz,pow_one]; field_simp
  exact (by decide : ¬ (2:ℕ) ∣ 1) (target_exponent_dvd eq)

/-- Both frequencies remain distinct at every positive stride, and the coefficient
of the dominant one is nonzero at every offset. -/
theorem distinct_progression (r d : ℕ) (hd : 0<d) :
    phi^d ≠ 0 ∧ phi^d ≠ conjugate^d ∧ plusAmp r ≠ 0 := by
  have fib (k : ℕ) : phi^k-conjugate^k = (Nat.fib k:Golden)*(phi-conjugate) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k h0 h1 =>
      have step (x : Golden) (h : x^2=x+1) : x^(k+2)=x^(k+1)+x^k := by
        rw [pow_add,h,pow_succ]; ring
      rw [step phi phi_eq,step conjugate conj_eq,Nat.fib_add_two,Nat.cast_add]
      linear_combination h1+h0
  have norm : (3+phi)*(3+conjugate)=11 := by unfold conjugate; linear_combination -phi_eq
  have nonzero : (3+phi)*(3+conjugate) ≠ 0 := norm.trans_ne (by norm_num)
  refine ⟨pow_ne_zero _ phi_ne,?_,div_ne_zero (mul_ne_zero (left_ne_zero_of_mul nonzero) (pow_ne_zero _ phi_ne)) sep⟩
  apply sub_ne_zero.mp
  rw [fib]
  exact mul_ne_zero (by exact_mod_cast (Nat.fib_pos.mpr hd).ne') sep

theorem other_progression_nonzero (r d : ℕ) : conjugate^d≠0 ∧ minusAmp r≠0 := by
  refine ⟨pow_ne_zero d conj_ne,?_⟩
  intro zero
  exact nonsquare_amplitudes r ⟨0,by simp [zero]⟩

theorem mapped_binet {K : Type*} [Field K] [Algebra Golden K] (r d n : ℕ) :
    (lucasFibonacciSum (r+d*n):K) =
      algebraMap Golden K (plusAmp r)*(algebraMap Golden K (phi^d))^n+
      algebraMap Golden K (minusAmp r)*(algebraMap Golden K (conjugate^d))^n := by
  simpa only [map_natCast,map_add,map_mul,map_pow] using congrArg (algebraMap Golden K) (binet_progression r d n)

#print axioms distinct_progression
#print axioms binet_progression
#print axioms nonsquare_amplitudes
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
