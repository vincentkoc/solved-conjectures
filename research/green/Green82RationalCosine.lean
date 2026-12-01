import Green82ReciprocalMask

/-! # Integer frequency masks at rational points of the period -/

open Polynomial Complex Green82ReciprocalMask

namespace Green82RationalCosine

noncomputable def point (t : ℝ) : ℂ := Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*t)

noncomputable def cosineSum (A : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ a ∈ A, Real.cos (2*Real.pi*a*t)

theorem pair_eval {D k : ℕ} (h : k ≤ D) (t : ℝ) :
    aeval (point t) (pair D k) =
    (point t)^D * (2*(Real.cos (2*Real.pi*k*t) : ℂ)) := by
  let v : ℂ := 2*Real.pi*Complex.I*t
  change aeval (Complex.exp v) (pair D k) =
    Complex.exp v^D * (2*(Real.cos (2*Real.pi*k*t) : ℂ))
  simp only [pair,map_add,map_pow,aeval_X,← Complex.exp_nat_mul,Complex.ofReal_cos,Complex.cos]
  push_cast [Nat.cast_sub h]
  have plus : ((D:ℂ)+k)*v = D*v+(2*Real.pi*k*t)*Complex.I := by dsimp [v]; ring
  have minus : ((D:ℂ)-k)*v = D*v+(-(2*Real.pi*k*t))*Complex.I := by dsimp [v]; ring
  rw [plus,minus,Complex.exp_add,Complex.exp_add]
  ring

theorem abs_cos (a : ℤ) (t : ℝ) :
    Real.cos (2*Real.pi*a.natAbs*t) = Real.cos (2*Real.pi*a*t) := by
  cases a with
  | ofNat a => simp
  | negSucc a =>
    rw [← Real.cos_neg (2*Real.pi*(Int.negSucc a:ℤ)*t)]
    congr 1
    push_cast
    simp [Int.natAbs]
    ring

theorem mask_eval {A : Finset ℤ} {D : ℕ} (hD : ∀ a ∈ A, a.natAbs ≤ D) (t : ℝ) :
    aeval (point t) (mask D A) = (point t)^D * (2*(cosineSum A t : ℂ)) := by
  simp only [mask,map_sum,cosineSum,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [pair_eval (hD a ha),abs_cos]

theorem zero_iff {A : Finset ℤ} {D : ℕ} (hD : ∀ a ∈ A, a.natAbs ≤ D) (t : ℝ) :
    cosineSum A t=0 ↔ aeval (point t) (mask D A)=0 := by
  rw [mask_eval hD]
  simp [point]

theorem cyclotomic_iff {A : Finset ℤ} {D : ℕ} (hD : ∀ a ∈ A, a.natAbs ≤ D) (t : ℚ) :
    cosineSum A t=0 ↔ cyclotomic t.den ℤ ∣ mask D A := by
  have h : IsPrimitiveRoot (point (t:ℝ)) t.den := by
    simpa [point] using Complex.isPrimitiveRoot_exp_rat t
  rw [zero_iff hD,cyclotomic_eq_minpoly h t.pos]
  constructor
  · apply minpoly.isIntegrallyClosed_dvd (h.isIntegral t.pos)
  · rintro ⟨Q,hQ⟩
    rw [hQ,map_mul,minpoly.aeval,zero_mul]

#print axioms cyclotomic_iff
end Green82RationalCosine
