import LucasFibonacciToralGaps

/-! Catalan's identity with the exact determinant on both Hosoya diagonals. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Filter

def value (s : HosoyaNeighbor) (n : ℕ) : ℤ := s.value n

theorem step (s : HosoyaNeighbor) (n : ℕ) : value s (n+2)=value s (n+1)+value s n := by
  unfold value
  exact_mod_cast s.value_step n

theorem jump (s : HosoyaNeighbor) (n h : ℕ) :
    value s (n+h+1)=Nat.fib (h+1)*value s (n+1)+Nat.fib h*value s n := by
  induction h using Nat.twoStepInduction with
  | zero => simp
  | one => simp [step,Nat.fib_add_two]
  | more h h₀ h₁ =>
    rw [show n+(h+2)+1=n+h+1+2 by omega,step,show n+h+1+1=n+(h+1)+1 by omega,h₁,h₀,
      show h+2+1=(h+1)+2 by omega,Nat.fib_add_two (n:=h+1),Nat.fib_add_two (n:=h)]
    push_cast
    ring

theorem adjacent (s : HosoyaNeighbor) (n : ℕ) :
    value s n*value s (n+2)-value s (n+1)^2=(-11)*(-1)^n := by
  induction n with
  | zero => cases s <;> decide
  | succ n ih =>
    rw [pow_succ]
    have ss := step s n
    have tt := step s (n+1)
    change value s (n+1)*value s (n+1+2)-value s (n+2)^2=_
    simp only [tt,ss]
    rw [ss] at ih
    linear_combination -ih

theorem catalan (s : HosoyaNeighbor) (n h : ℕ) :
    value s n*value s (n+2*h)-value s (n+h)^2=(-11)*(-1)^n*(Nat.fib h:ℤ)^2 := by
  cases h with
  | zero => simp [pow_two]
  | succ h =>
    have a := jump s n h
    have b := jump s (n+1) h
    have c := jump s (n+h+1) h
    have i := adjacent s n
    rw [show n+1+h+1=n+h+1+1 by omega] at b
    rw [show n+h+1+h+1=n+2*(h+1) by omega] at c
    change value s n*value s (n+2*(h+1))-value s (n+h+1)^2=_
    simp only [c,b,a]
    linear_combination (Nat.fib (h+1):ℤ)^2*i

def radiusOffset (h : ℕ) : ℤ := (-1)^h*(Nat.fib h:ℤ)^2

theorem mirror_formula {H h : ℕ} (le : h≤H) (s : HosoyaNeighbor) (n : ℕ) :
    value s (n+H-h)*value s (n+H+h)=value s (n+H)^2+
      ((-11)*(-1)^(n+H))*radiusOffset h := by
  have eq := catalan s (n+H-h) h
  rw [show n+H-h+2*h=n+H+h by omega,show n+H-h+h=n+H by omega] at eq
  have sign : (-1:ℤ)^(n+H)*(-1)^h=(-1)^(n+H-h) := by
    rw [←pow_add,show n+H+h=n+H-h+2*h by omega,pow_add,pow_mul]
    norm_num
  unfold radiusOffset
  linear_combination eq+11*(Nat.fib h:ℤ)^2*sign

theorem value_grows (s : HosoyaNeighbor) : Tendsto s.value atTop atTop := by
  have pos (n : ℕ) : 0 < s.value n := by
    induction n using Nat.twoStepInduction with
    | zero => cases s <;> decide
    | one => cases s <;> decide
    | more n h j => rw [s.value_step];omega
  have strict : StrictMono s.value := strictMono_nat_of_lt_succ (fun n => by
    cases n with
    | zero => cases s <;> decide
    | succ n => rw [show n+1+1=n+2 by omega,s.value_step];have := pos n;omega)
  exact strict.tendsto_atTop

#print axioms catalan
#print axioms mirror_formula
end Arxiv.«2211.10788».MirroredSquareClasses
