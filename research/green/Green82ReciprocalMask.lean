import Mathlib

/-! # Reciprocal frequency masks and the half-period zero -/

open Polynomial

namespace Green82ReciprocalMask

noncomputable def pair (D k : ℕ) : ℤ[X] := X^(D-k) + X^(D+k)

noncomputable def mask (D : ℕ) (A : Finset ℤ) : ℤ[X] := ∑ a ∈ A, pair D a.natAbs

theorem mass (D : ℕ) (A : Finset ℤ) : (mask D A).eval 1 = 2 * (A.card : ℤ) := by
  simp [mask,pair,eval_finsetSum]
  ring

theorem parity_power {D k : ℕ} (hk : k ≤ D) : (-1:ℤ)^(D-k) = (-1:ℤ)^(D+k) := by
  calc
    (-1:ℤ)^(D-k) = (-1:ℤ)^(D-k)*((-1:ℤ)^2)^k := by simp
    _ = (-1:ℤ)^((D-k)+2*k) := by rw [pow_add,pow_mul]
    _ = _ := by congr 1; omega

theorem monomial_derivative (n : ℕ) :
    (-1:ℤ)*((X^n : ℤ[X]).derivative.eval (-1)) = n*(-1:ℤ)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow]
    simp only [Nat.succ_sub_one,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_succ,pow_succ (-1:ℤ) n]
    ring

theorem pair_derivative {D k : ℕ} (hk : k ≤ D) :
    (-1:ℤ)*(pair D k).derivative.eval (-1) = D*(pair D k).eval (-1) := by
  simp only [pair,derivative_add,eval_add,mul_add,monomial_derivative,eval_pow,eval_X]
  rw [parity_power hk,Nat.cast_sub hk,Nat.cast_add]
  ring

theorem mask_derivative {D : ℕ} {A : Finset ℤ} (h : ∀ a ∈ A, a.natAbs ≤ D) :
    (-1:ℤ)*(mask D A).derivative.eval (-1) = D*(mask D A).eval (-1) := by
  simp only [mask,derivative_sum,eval_finsetSum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a ha => pair_derivative (h a ha))

theorem square_factor {P : ℤ[X]} {r : ℤ} (hr : P.eval r = 0) (hd : P.derivative.eval r=0) :
    (X-C r)^2 ∣ P := by
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr hr : X-C r ∣ P)
  rw [hQ,derivative_mul] at hd
  have hQr : Q.eval r=0 := by simpa using hd
  obtain ⟨T,hT⟩ := (dvd_iff_isRoot.mpr hQr : X-C r ∣ Q)
  exact ⟨T,by rw [hQ,hT,pow_two,mul_assoc]⟩

theorem half_period_factor {D : ℕ} {A : Finset ℤ} (h : ∀ a ∈ A, a.natAbs ≤ D)
    (hz : (mask D A).eval (-1) = 0) : (X+1)^2 ∣ mask D A := by
  have h' := mask_derivative h
  rw [hz,mul_zero] at h'
  simpa using square_factor hz (by linarith : (mask D A).derivative.eval (-1)=0)

#print axioms half_period_factor
end Green82ReciprocalMask
