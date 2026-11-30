import HosoyaCompanionNormDefect

/-! The integer nearest to the golden-ratio multiple of a high upper value is its successor. -/
namespace Arxiv.«2211.10788».CompanionPrimeTests

def rounded (a : ℕ) := (a+Nat.sqrt (5*a^2)+1)/2

def companion (a : ℕ) : ℕ :=
  if a=0 then 1 else if a=1 then 4 else if a=4 then 5 else if a=5 then 9 else if a=9 then 14 else rounded a

theorem upper_strict : StrictMono lucasFibonacciSum := by
  intro a b h
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.fib_mono h.le)) (Nat.fib_add_two_strictMono h)

theorem successor_le (n : ℕ) : lucasFibonacciSum (n+1)≤4*lucasFibonacciSum n := by
  cases n with
  | zero => decide
  | succ n =>
    change lucasFibonacciSum (n+2)≤4*lucasFibonacciSum (n+1)
    rw [lucas_fibonacci_sum_recurrence]
    have h : lucasFibonacciSum n<lucasFibonacciSum (n+1) := upper_strict (Nat.lt_succ_self n)
    omega

private theorem nearest_of_band {a b E : ℕ} (inc : a≤b)
    (low : (2*b-a)^2≤5*a^2+E) (high : 5*a^2≤(2*b-a)^2+E)
    (gap : E+1<2*(2*b-a)) : rounded a=b := by
  let x := 2*b-a
  have pos : 0<x := by dsimp [x];omega
  have l : x-1+1=x := by omega
  have u : x-1≤Nat.sqrt (5*a^2) := by
    apply Nat.le_sqrt.mpr
    change x^2≤5*a^2+E at low
    change E+1<2*x at gap
    nlinarith only [low,gap,congrArg (fun j : ℕ => j^2) l,l]
  have v : Nat.sqrt (5*a^2)<x+1 := by
    apply Nat.sqrt_lt.mpr
    change 5*a^2≤x^2+E at high
    change E+1<2*x at gap
    nlinarith only [high,gap]
  dsimp [rounded,x] at *
  omega

theorem scaled_rounded {n h : ℕ} (pos : 0<h) (above : 23*h≤lucasFibonacciSum n) :
    companion (h*lucasFibonacciSum n)=h*lucasFibonacciSum (n+1) := by
  let u := lucasFibonacciSum n
  let v := lucasFibonacciSum (n+1)
  have uv : u<v := upper_strict (Nat.lt_succ_self n)
  change 23*h≤u at above
  have su : 23*h*h≤h*u := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left h above
  have hu : 23≤h*u := by nlinarith only [su,Nat.mul_self_le_mul_self (show 1≤h by omega)]
  change companion (h*u)=h*v
  rw [companion,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have mono := Nat.mul_le_mul_left h uv.le
  let x := 2*(h*v)-h*u
  have sum : x+h*u=2*(h*v) := by dsimp [x];omega
  have he := upper_norm n
  change (v:ℤ)^2-u*v-(u:ℤ)^2=11*(-1)^n at he
  have sumZ : (x:ℤ)+h*u=2*(h*v) := by exact_mod_cast sum
  have eq : (x:ℤ)^2-5*((h:ℤ)*u)^2=44*h^2*(-1)^n := by
    linear_combination (x-h*u+2*h*v)*sumZ + 4*(h:ℤ)^2*he
  have band : (x^2≤5*(h*u)^2+44*h^2) ∧ (5*(h*u)^2≤x^2+44*h^2) := by
    rcases Nat.even_or_odd n with even|odd
    · rw [even.neg_one_pow,mul_one] at eq
      constructor <;> zify <;> nlinarith only [eq,sq_nonneg (h:ℤ)]
    · rw [odd.neg_one_pow] at eq
      constructor <;> zify <;> nlinarith only [eq,sq_nonneg (h:ℤ)]
  apply nearest_of_band mono band.1 band.2
  change 44*h^2+1<2*x
  nlinarith only [su,sum,mono,Nat.mul_self_le_mul_self (show 1≤h by omega)]

theorem companion_upper (n : ℕ) : companion (lucasFibonacciSum n)=lucasFibonacciSum (n+1) := by
  by_cases small : n<5
  · interval_cases n <;> try decide
    change (14+Nat.sqrt 980+1)/2=23
    have lo : 31≤Nat.sqrt 980 := Nat.le_sqrt.mpr (by decide)
    have hi : Nat.sqrt 980<32 := Nat.sqrt_lt.mpr (by decide)
    omega
  · have above := upper_strict.monotone (show 5≤n by omega)
    change 23≤lucasFibonacciSum n at above
    simpa using scaled_rounded (h:=1) (by decide) (by simpa using above)

theorem companion_size (a : ℕ) : a<companion a ∧ companion a≤4*(a+1) := by
  have lo : 2*a≤Nat.sqrt (5*a^2) := Nat.le_sqrt.mpr (by nlinarith)
  have hi : Nat.sqrt (5*a^2)<3*a+1 := Nat.sqrt_lt.mpr (by nlinarith)
  simp only [companion,rounded]
  split_ifs <;> omega

#print axioms companion_size
#print axioms scaled_rounded
#print axioms companion_upper
end Arxiv.«2211.10788».CompanionPrimeTests
