import Green33SquareOrderOddDivisors
import Green33SquareOrderFourCharacters
import Green33SquareOrderBinaryQuotients

/-! At even m with an odd prime divisor, the same positive budget
would have to be a square and the product of consecutive positive integers. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33TorsionDeficit
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem Profile.even_impossible (m:ℕ) (P:Profile G (2*m:ℕ)) (size:Fintype.card G=m^2)
    (large:2 < m) (even:Even m) (small:(twoTorsion G).card≤2)
    (p:ℕ) (prime:p.Prime) (odd:Odd p) (pd:p∣m):False:=by
  obtain ⟨t,r⟩:=P.prime_budget m p size prime odd pd
  have dv:4∣Fintype.card G:=by
    obtain ⟨b,h⟩:=even
    refine ⟨b^2,?_⟩
    rw [size,h];ring
  obtain ⟨φ,sur⟩:=onto_four dv small
  let B:=P.project φ sur
  obtain ⟨u,hu⟩:=four_quotient B.mask _ _ (by exact_mod_cast (show 0<2*m by omega)) B.center B.mass B.law
  have rt:(t:ℤ)*(t+1)=(2*m:ℕ):=by exact_mod_cast r
  have tp:0<t:=by by_contra! bad;simp [show t=0 by omega] at r;omega
  have lo:0<(t:ℤ):=by exact_mod_cast tp
  have sq:|u|^2=(2*m:ℕ):=by rwa [sq_abs]
  by_cases h:|u|≤(t:ℤ)
  · have bd:=mul_self_le_mul_self (abs_nonneg u) h
    nlinarith only [lo,bd,rt,sq]
  have h':(t:ℤ)+1≤|u|:=by omega
  have bd:=mul_self_le_mul_self (show 0≤(t:ℤ)+1 by omega) h'
  nlinarith only [lo,bd,rt,sq]

#print axioms Profile.even_impossible
end
end Green33SquareOrder
