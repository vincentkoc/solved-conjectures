import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A two-step mixing estimate for finite abelian groups. -/
open Finset
namespace Green33CoverCounting
variable {G : Type*} [AddCommGroup G] [Fintype G]

private noncomputable def step (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ a ∈ A, f (x + a)

private noncomputable def back (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ a ∈ A, f (x - a)

private noncomputable def pairing (f g : G → ℝ) : ℝ := ∑ x, f x * g x

private theorem adjoint (A : Finset G) (f g : G → ℝ) :
    pairing (step A f) g = pairing f (back A g) := by
  classical
  simp only [pairing, step, back, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := A)]
  apply sum_congr rfl
  intro a _
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (by simp)

omit [Fintype G] in
private theorem commute (A : Finset G) (f : G → ℝ) :
    step A (back A f) = back A (step A f) := by
  funext x
  simp only [step, back]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  congr 1
  abel

omit [AddCommGroup G] in
private theorem pairing_comm (f g : G → ℝ) : pairing f g = pairing g f := by
  simp only [pairing, mul_comm]

private theorem equal_norm (A : Finset G) (f : G → ℝ) :
    pairing (back A f) (back A f) = pairing (step A f) (step A f) := by
  calc
    _ = pairing (step A (back A f)) f := (adjoint A _ _).symm
    _ = pairing (back A (step A f)) f := by rw [commute]
    _ = pairing f (back A (step A f)) := pairing_comm _ _
    _ = _ := (adjoint A _ _).symm

omit [AddCommGroup G] in
private theorem norm_bound (f : G → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    pairing f f ≤ Fintype.card G * C^2 := by
  calc
    _ ≤ ∑ _x : G, C^2 := sum_le_sum fun x _ => by
      have := mul_self_le_mul_self (abs_nonneg (f x)) (h x)
      simpa [sq_abs, ← sq] using this
    _ = _ := by simp

/-- A bound on a second sum of translates controls the variance of one sum of translates. -/
theorem sum_translate_sq_le (A : Finset G) (f : G → ℝ) (L : ℝ) (nonneg : 0 ≤ L)
    (unit : ∀ x, |f x| ≤ 1)
    (two : ∀ x, |∑ a ∈ A, ∑ b ∈ A, f (x+a+b)| ≤ L) :
    ∑ x, (∑ a ∈ A, f (x+a))^2 ≤ Fintype.card G * L := by
  let u := step A f
  have C := sum_mul_sq_le_sq_mul_sq (univ : Finset G) f (back A u)
  change pairing f (back A u) ^ 2 ≤ _ at C
  simp only [sq] at C ⊢
  change _ ≤ pairing f f * pairing (back A u) (back A u) at C
  rw [← adjoint A f u, equal_norm] at C
  have hf : pairing f f ≤ (Fintype.card G : ℝ) := by simpa using norm_bound f 1 unit
  have hu : pairing (step A u) (step A u) ≤ Fintype.card G * L^2 := norm_bound _ L two
  have hmul := mul_le_mul hf hu (sum_nonneg fun x _ => mul_self_nonneg ((step A u) x)) (by positivity)
  have base : 0 ≤ (Fintype.card G : ℝ) * L := by positivity
  change pairing u u ≤ (Fintype.card G : ℝ) * L
  have bound : (pairing u u)^2 ≤ ((Fintype.card G : ℝ)*L)^2 := by
    calc
      _ ≤ (Fintype.card G : ℝ)*((Fintype.card G : ℝ)*L^2) := by simpa only [sq, u] using C.trans hmul
      _ = _ := by ring
  exact (sq_le_sq₀ (sum_nonneg fun x _ => mul_self_nonneg (u x)) base).mp bound

#print axioms sum_translate_sq_le
end Green33CoverCounting
