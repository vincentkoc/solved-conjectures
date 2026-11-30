import HosoyaCoindexRankTest

/-! All Fibonacci recurrences modulo a testing prime return after four times its rank. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset DicksonDivisors
open scoped Classical
noncomputable section

def indexWeight (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 11<p then @coindex p ⟨h.1⟩ else 0

def capacity (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 11<p then
    letI : Fact p.Prime := ⟨h.1⟩
    4*fibonacciStepRank p 1
  else p

theorem recurrence_shift {p : ℕ} (f : ℕ → ZMod p)
    (step : ∀ n, f (n+2)=f n+f (n+1)) (n k : ℕ) :
    f (n+k)=(Nat.fib k:ZMod p)*f (n+1)+((Nat.fib (k+1):ZMod p)-Nat.fib k)*f n := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h0 h1 =>
    rw [show n+(k+2)=(n+k)+2 by omega,step,h0,show n+k+1=n+(k+1) by omega,h1]
    simp only [show k+2+1=k+1+2 by omega,Nat.fib_add_two,Nat.cast_add]
    ring

private theorem cassini (p n : ℕ) :
    (Nat.fib (n+1):ZMod p)^2-Nat.fib n*Nat.fib (n+1)-(Nat.fib n:ZMod p)^2=(-1)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [show n+1+1=n+2 by omega,Nat.fib_add_two,Nat.cast_add,pow_succ] at ⊢
    linear_combination -ih

theorem four_rank_period {p : ℕ} [Fact p.Prime] (f : ℕ → ZMod p)
    (step : ∀ n,f (n+2)=f n+f (n+1)) : Function.Periodic f (4*fibonacciStepRank p 1) := by
  let r := fibonacciStepRank p 1
  have zero : (Nat.fib r:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr
    (by simpa using (fibonacciStepRank_dvd_iff p 1 r).mp (dvd_refl r))
  let c : ZMod p := Nat.fib (r+1)
  have sq : c^2=(-1)^r := by simpa only [zero,zero_mul,zero_pow (by decide : 2≠0),sub_zero] using cassini p r
  have pow : c^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have shift (n : ℕ) : f (n+r)=c*f n := by simpa [zero,c] using recurrence_shift f step n r
  intro n
  change f (n+4*r)=f n
  rw [show n+4*r=n+r+r+r+r by omega,shift,shift,shift,shift]
  linear_combination f n * pow

theorem rank_positive {p : ℕ} [Fact p.Prime] : 0<fibonacciStepRank p 1 := by
  exact (Nat.find_spec (p:=fun n => 0<n ∧ p∣Nat.fib (1*n)) _).1

theorem capacity_pos {p : ℕ} (hp : p.Prime) : 0<capacity p := by
  let : Fact p.Prime := ⟨hp⟩
  unfold capacity
  split
  · exact Nat.mul_pos (by decide) rank_positive
  · exact hp.pos

theorem capacity_cost {p : ℕ} (hp : p.Prime) : capacity p*indexWeight p≤8*p := by
  by_cases big : 11<p
  · let : Fact p.Prime := ⟨hp⟩
    let r := fibonacciStepRank p 1
    let m := if r∣p-1 then p-1 else p+1
    have div : r∣m := (coindex_torus_data (p:=p) (by omega) (by omega) (by omega)).1
    have eq : r*(m/r)=m := Nat.mul_div_cancel' div
    have le : m≤2*p := by dsimp [m];split <;> omega
    change capacity p*indexWeight p≤8*p
    simp only [capacity,indexWeight,dif_pos (show p.Prime ∧ 11<p from ⟨hp,big⟩)]
    change 4*r*(m/r)≤8*p
    nlinarith only [eq,le]
  · simp [indexWeight,big]

#print axioms four_rank_period
#print axioms capacity_cost
end
end Arxiv.«2211.10788».HosoyaLargerSieve
