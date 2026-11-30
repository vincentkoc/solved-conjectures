import AlmostPerfectMinusOneSpacing
import QuasiperfectOddSquare

/-! # Separating the possible extra factor two in integers with odd divisor sum -/

namespace AlmostPerfectNumbers.NegativeShift
open Nat
open scoped ArithmeticFunction.sigma

theorem square_shape {n : ℕ} (hs : Odd (σ 1 n)) :
    ∃ h m : ℕ, (h=1 ∨ h=2) ∧ 0 < m ∧ n=h*m^2 := by
  have hn : n≠0 := by rintro rfl; simp at hs
  let k := n.factorization 2
  let t := n/2^k
  have cp : Nat.Coprime 2 t := Nat.coprime_ordCompl Nat.prime_two hn
  have split : 2^k*t=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [←split,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left k),
    Nat.odd_mul] at hs
  obtain ⟨v,hv⟩ := QuasiperfectNumbers.DivisorSpacing.square_of_odd_of_odd_sigma t
    (Nat.coprime_two_left.mp cp) hs.2
  have vp : 0<v := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [hv,z] at split
    omega
  let m := 2^(k/2)*v
  have mp : 0 < m := by dsimp [m]; positivity
  have power : 2^k=2^(k%2)*(2^(k/2))^2 := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have form : n=2^(k%2)*m^2 := by rw [←split,power,hv]; dsimp [m]; ring
  refine ⟨2^(k%2),m,?_,mp,form⟩
  rcases Nat.mod_two_eq_zero_or_one k with eq|eq
  · simp [eq]
  · simp [eq]

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.square_shape
