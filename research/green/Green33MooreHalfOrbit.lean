import Mathlib

/-! A half-period exchange in the quadratic Fourier recurrence at Moore equality. -/
namespace Green33MooreOrbit
open Finset Polynomial
open scoped Polynomial

private theorem difference_product (x y : ℕ → ℂ) (c : ℂ)
    (fx : ∀ j, x (j+1) = c - (x j)^2) (fy : ∀ j, y (j+1) = c - (y j)^2)
    (s : ℕ) :
    x s - y s = (∏ j ∈ range s, -(x j + y j)) * (x 0 - y 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, fx, fy]
    calc
      _ = -(x s + y s) * (x s - y s) := by ring
      _ = _ := by rw [ih]; ring

private theorem reduction_at_one {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ p) (P : ℤ[X]) (zero : aeval ζ P = 0) :
    ((P.eval 1 : ℤ) : ZMod p) = 0 := by
  obtain ⟨Q, eq⟩ := minpoly.isIntegrallyClosed_dvd (prim.isIntegral (Fact.out : p.Prime).pos) zero
  rw [←cyclotomic_eq_minpoly prim (Fact.out : p.Prime).pos] at eq
  rw [eq, eval_mul, eval_one_cyclotomic_prime]
  push_cast
  simp

/-- A pair of trajectories that swap after s steps must already agree if the
derivative product reduces to a value other than minus one modulo p. -/
theorem half_orbit_equal {p : ℕ} [Fact p.Prime] {ζ : ℂ} (prim : IsPrimitiveRoot ζ p)
    (A B : ℕ → ℤ[X]) (k : ℕ) (s : ℕ) (c : ℂ)
    (massA : ∀ j, (A j).eval 1 = k) (massB : ∀ j, (B j).eval 1 = k)
    (fx : ∀ j, aeval ζ (A (j+1)) = c - (aeval ζ (A j))^2)
    (fy : ∀ j, aeval ζ (B (j+1)) = c - (aeval ζ (B j))^2)
    (ab : aeval ζ (A s) = aeval ζ (B 0)) (ba : aeval ζ (B s) = aeval ζ (A 0))
    (residue : (-(2*(k:ZMod p)))^s ≠ -1) : aeval ζ (A 0) = aeval ζ (B 0) := by
  by_contra ne
  have id := difference_product (fun j => aeval ζ (A j)) (fun j => aeval ζ (B j)) c fx fy s
  rw [ab,ba] at id
  let P : ℤ[X] := (∏ j ∈ range s, -(A j+B j))+1
  have vanish : aeval ζ P=0 := by
    simp only [P,map_add,map_one,map_prod,map_neg]
    apply (mul_right_cancel₀ (sub_ne_zero.mpr ne))
    linear_combination -id
  have red := reduction_at_one prim P vanish
  simp only [P,eval_add,eval_prod,eval_neg,eval_one,massA,massB,prod_const,card_range] at red
  push_cast at red
  apply residue
  simpa only [two_mul] using (eq_neg_of_add_eq_zero_left red)

/-- For each prime five modulo eight, one of the two square roots of minus
one has derivative product one at the quarter exponent. -/
theorem selected_root {p : ℕ} [Fact p.Prime] (cls : p%8=5) :
    ∃ s : ℕ, Odd s ∧ p=4*s+1 ∧ (2:ZMod p)^(2*s) = -1 ∧
      ∃ a : ZMod p, a^2 = -1 ∧ (-(2*a))^s = 1 := by
  let s:=p/4
  have odd : Odd s := ⟨p/8, by dsimp [s]; omega⟩
  have size : p=4*s+1 := by dsimp [s]; omega
  have two : (2:ZMod p)≠0 := by
    have small : 2<p := by omega
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) small)
  have ns : ¬IsSquare (2:ZMod p) := fun h => by
    rcases (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp h with hx|hx <;> omega
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one (p:=p) two).resolve_left
    (fun one => ns ((ZMod.euler_criterion p two).mpr one))
  rw [show p/2=2*s by omega] at neg
  let h:ZMod p:=(2:ZMod p)^s
  have hh : h^2 = -1 := by simpa only [h,←pow_mul,Nat.mul_comm s 2] using neg
  have sq : ((-(2*h))^s)^2 = 1 := by
    rw [←pow_mul, Nat.mul_comm s 2,pow_mul,neg_sq,mul_pow,hh]
    rw [mul_pow,←pow_mul,neg,odd.neg_one_pow];ring
  obtain one|minus := sq_eq_one_iff.mp sq
  · exact ⟨s,odd,size,neg,h,hh,one⟩
  · refine ⟨s,odd,size,neg,-h,by simpa using hh,?_⟩
    rw [odd.neg_pow] at minus
    rw [mul_neg,neg_neg]
    linear_combination -minus

#print axioms half_orbit_equal
#print axioms selected_root
end Green33MooreOrbit
