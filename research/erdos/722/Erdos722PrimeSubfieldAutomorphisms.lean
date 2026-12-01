import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic

/-! Count the field automorphisms over the prime subfield in arbitrary
finite characteristic. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K]
noncomputable section

def primeRingAlgEquiv (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) where
  toFun e := { e with
    commutes' := RingHom.congr_fun (show e.toRingHom.comp (algebraMap (ZMod p) K)=algebraMap (ZMod p) K from Subsingleton.elim _ _) }
  invFun e := e.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl

theorem prime_power_automorphisms (p : ℕ) [hp : Fact p.Prime] [Fintype K] [CharP K p]
    {d : ℕ} (size : Fintype.card K=p^d) : Nat.card (K ≃+* K)=d := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  rw [Nat.card_congr (primeRingAlgEquiv (K:=K) p),IsGalois.card_aut_eq_finrank]
  exact Nat.pow_right_injective hp.out.two_le ((FiniteField.pow_finrank_eq_card p K).trans size)

#print axioms primeRingAlgEquiv
#print axioms prime_power_automorphisms
end
end Erdos722.SublinePencils
