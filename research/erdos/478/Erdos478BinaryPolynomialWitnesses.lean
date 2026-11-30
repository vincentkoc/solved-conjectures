import Erdos478QuadraticOrbitIsolation
import Mathlib.Data.Nat.Bits

/-! A rational prime and a power of its Frobenius together with checkable
factorizations that isolate exactly two moving roots. -/

namespace Erdos478.FrobeniusCertificates

def certifiedLength (k : ℕ) : Prop :=
  ∃ q d : ℕ, ∃ u v A B C D : List ℕ, q.Prime ∧ passes q k d u v A B C D (q^d).bits

#print axioms certifiedLength
end Erdos478.FrobeniusCertificates
