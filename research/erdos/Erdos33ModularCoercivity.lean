import Erdos33OddDifferenceFibres

/-! Each multiplier averages along cosets of its image. Its real quadratic
form is nonnegative, while the zero multiplier supplies a diagonal term
at every frequency, including for composite odd moduli. -/

open Finset Erdos33SquareRootWeights Erdos33OddDifferenceFibres

namespace Erdos33ModularCoercivity

def line {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (x i : ZMod q) := ∑ y,f (i+x*y)

theorem line_shift {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (x i t : ZMod q) :
    line f x (i+x*t)=line f x i := by
  unfold line
  have h (y : ZMod q) : i+x*t+x*y=i+x*(t+y) := by ring
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.addLeft t) (fun y => f (i+x*y))

theorem line_squares {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (x : ZMod q) :
    ∑ i,(line f x i)^2=(q:ℝ)*∑ i,f i*line f x i := by
  have translate (y : ZMod q) : (∑ i,f (i+x*y)*line f x i)=∑ i,f i*line f x i := by
    calc
      _ = ∑ i,f (i+x*y)*line f x (i+x*y) := sum_congr rfl (fun i _ => by rw [line_shift])
      _ = _ := Equiv.sum_comp (Equiv.addRight (x*y)) (fun i => f i*line f x i)
  calc
    _ = ∑ i,∑ y,f (i+x*y)*line f x i := by
      apply sum_congr rfl
      intro i _
      rw [←sum_mul,←line,sq]
    _ = ∑ y : ZMod q,∑ i,f i*line f x i := by rw [sum_comm];simp_rw [translate]
    _ = _ := by simp [ZMod.card]

theorem coercive {q : ℕ} [NeZero q] (odd : Odd q) (f : ZMod q → ℝ) :
    (q:ℝ)*(∑ i,(f i)^2) ≤ ∑ i,f i*(∑ a,(row i a:ℝ)*f a) := by
  have nn (x : ZMod q) : 0 ≤ ∑ i,f i*line f x i := by
    have h : 0 ≤ ∑ i,(line f x i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [line_squares] at h
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)
  have special : (∑ i,f i*line f 0 i)=(q:ℝ)*∑ i,(f i)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [line,ZMod.card,sq,mul_left_comm]
  rw [←special]
  calc
    _ ≤ ∑ x : ZMod q,∑ i,f i*line f x i := single_le_sum (fun x _ => nn x) (mem_univ _)
    _ = _ := by
      rw [sum_comm]
      simp only [weighted_row odd,line,mul_sum]

end Erdos33ModularCoercivity
