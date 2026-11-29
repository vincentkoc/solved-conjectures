import LucasFibonacciHalfIndexCertificates
import HosoyaCertificateQuartics

/-! Cassini's identity in the coordinates of the two factors of the value minus one. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

def fibFactor (upper : Bool) (t : ℕ) : Bool := upper == decide (t%2=0)

def value (upper : Bool) (m : ℕ) :=
  if upper then lucasFibonacciSum (2*(m+1)) else lowerNeighborAtAddTwo (2*m)

theorem value_factored (upper : Bool) (m : ℕ) :
    let f := halfIndexFactors upper (m+1)
    value upper m=f.1*f.2+1 := halfIndexFactors_product upper m

private theorem fib_range (m : ℕ) :
    0<Nat.fib (m+1) ∧ Nat.fib (m+1)≤Nat.fib (m+2) ∧ Nat.fib (m+2)≤2*Nat.fib (m+1) := by
  refine ⟨Nat.fib_pos.mpr (by omega),Nat.fib_mono (by omega),?_⟩
  rw [Nat.fib_add_two]
  have := Nat.fib_mono (show m ≤ m+1 by omega)
  omega

theorem factor_bounds (upper : Bool) (m : ℕ) :
    let f := halfIndexFactors upper (m+1)
    0<f.1 ∧ Nat.fib (m+1)≤f.2 ∧ 0<f.2 ∧ f.1≤13*f.2 := by
  obtain ⟨ap,ab,ba⟩ := fib_range m
  cases upper <;> by_cases ev : (m+1)%2=0 <;>
    simp [halfIndexFactors,ev,show m+1+1=m+2 by omega] <;> omega

theorem cassini_factors (upper : Bool) (m : ℕ) :
    let t := m+1
    let f := halfIndexFactors upper t
    leading (fibFactor upper t)*(f.1:ℤ)^2+middle (decide (t%2=0))+trailing (fibFactor upper t)*(f.2:ℤ)^2 =
      (if t%2=0 then 5 else -5)*((f.1:ℤ)*f.2+1) := by
  let t := m+1
  let a := Nat.fib t
  let b := Nat.fib (t+1)
  obtain ⟨ap,ab,ba⟩ := fib_range m
  change a≤b at ab
  change b≤2*a at ba
  have r1 : a≤7*b := by omega
  have r2 : a≤2*b := by omega
  have r3 : b≤4*a := by omega
  have r4 : 6*a≤7*b := by omega
  have norm := fib_pair_norm t
  change (b:ℤ)^2-a*b-(a:ℤ)^2=(-1)^t at norm
  change leading (fibFactor upper t)*((halfIndexFactors upper t).1:ℤ)^2+middle (decide (t%2=0))+
    trailing (fibFactor upper t)*((halfIndexFactors upper t).2:ℤ)^2=
    (if t%2=0 then 5 else -5)*(((halfIndexFactors upper t).1:ℤ)*(halfIndexFactors upper t).2+1)
  have aa : Nat.fib t=a := rfl
  have bb : Nat.fib (t+1)=b := rfl
  by_cases ev : t%2=0
  · rw [((Nat.even_iff).2 ev).neg_one_pow] at norm
    cases upper <;> simp [halfIndexFactors,fibFactor,ev,leading,middle,trailing,aa,bb,
      Nat.cast_sub r1,Nat.cast_sub r2,Nat.cast_sub r3] <;> nlinarith only [norm]
  · rw [(Nat.odd_iff.mpr (by omega : t%2=1)).neg_one_pow] at norm
    cases upper <;> simp [halfIndexFactors,fibFactor,ev,leading,middle,trailing,aa,bb,
      Nat.cast_sub r2,Nat.cast_sub r4] <;> nlinarith only [norm]

#print axioms factor_bounds
#print axioms cassini_factors
end
end Arxiv.«2211.10788».HalfIndexOrder
