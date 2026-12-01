import Mathlib

/-! The large binary cyclotomic block in a degree with prime odd part. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial

theorem prime_power_on_one_side {K : Type*} [Field K] {A B G : K[X]} (cop : IsCoprime A B)
    (irr : Irreducible G) {D : ℕ} (dv : G^D ∣ A*B) : G^D ∣ A ∨ G^D ∣ B := by
  by_cases left : G∣A
  · exact Or.inl (irr.prime.pow_dvd_of_dvd_mul_right D
      (fun right => irr.not_isUnit (cop.isUnit_of_dvd' left right)) dv)
  · exact Or.inr (irr.prime.pow_dvd_of_dvd_mul_left D left dv)

theorem binary_cyclotomic_irreducible {q : ℕ} (pq : q.Prime) (odd : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) : Irreducible (cyclotomic q (ZMod 2)) := by
  apply irreducible_of_dvd_cyclotomic_of_natDegree (p:=2) (f:=1) (by simp)
    odd.coprime_two_left (dvd_refl _)
  rw [natDegree_cyclotomic,Nat.totient_prime pq]
  simpa [←orderOf_units] using ord.symm

theorem cyclotomic_power_in_binary {q : ℕ} (pq : q.Prime) (h : ℕ)
    {F : (ZMod 2)[X]} (eq : (X-1)*F=X*(X^(2^h*q)-1)) :
    cyclotomic q (ZMod 2)^(2^h) ∣ F := by
  let : Fact q.Prime := ⟨pq⟩
  let D := 2^h
  let Cq := cyclotomic q (ZMod 2)
  have pos : 0<D := by dsimp [D]; positivity
  have sub : (X^(2^h*q)-1:(ZMod 2)[X])=(X^q-1)^D := by
    dsimp [D]
    rw [sub_pow_char_pow,pow_mul',one_pow]
  have f : F=X*(X-1)^(D-1)*Cq^D := by
    apply mul_left_cancel₀ (show (X-1:(ZMod 2)[X])≠0 by simpa using X_sub_C_ne_zero (1:ZMod 2))
    rw [eq, sub, ←cyclotomic_prime_mul_X_sub_one (ZMod 2) q,mul_pow]
    rw [show (X-1)*(X*(X-1)^(D-1)*Cq^D)=X*Cq^D*((X-1)^(D-1)*(X-1)) by ring]
    rw [←pow_succ, Nat.sub_add_cancel pos]
    ring
  rw [f]
  exact dvd_mul_left _ _

#print axioms cyclotomic_power_in_binary
end CunninghamChain.JonesDegreeTests
