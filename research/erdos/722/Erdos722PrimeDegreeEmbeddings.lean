import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Algebra

/-! Ring embeddings between finite fields are determined in number by
their characteristics and extension degrees over the prime field. -/
namespace Erdos722.SublineEmbeddings
variable {K L : Type*} [Field K] [Field L]

def primeAlgebraHoms (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L] :
    (K →+* L) ≃ (K →ₐ[ZMod p] L) where
  toFun f := { f with
    commutes' := RingHom.congr_fun (show f.comp (algebraMap (ZMod p) K)=algebraMap (ZMod p) L from Subsingleton.elim _ _) }
  invFun f := f.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [Fintype L]

theorem prime_degree_hom_count (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    [CharP K p] [CharP L q] {d n : ℕ} (sk : Fintype.card K=p^d) (sl : Fintype.card L=q^n) :
    Nat.card (K →+* L)=if p=q ∧ d∣n then d else 0 := by
  classical
  by_cases eq : p=q
  · subst q
    let : Algebra (ZMod p) K := ZMod.algebra K p
    let : Algebra (ZMod p) L := ZMod.algebra L p
    have dk : Module.finrank (ZMod p) K=d :=
      Nat.pow_right_injective hp.out.two_le ((FiniteField.pow_finrank_eq_card p K).trans sk)
    have nl : Module.finrank (ZMod p) L=n :=
      Nat.pow_right_injective hp.out.two_le ((FiniteField.pow_finrank_eq_card p L).trans sl)
    rw [Nat.card_congr (primeAlgebraHoms (K:=K) (L:=L) p)]
    by_cases dv : d∣n
    · rw [if_pos ⟨rfl,dv⟩]
      exact (FiniteField.natCard_algHom_of_finrank_dvd (F:=ZMod p) (K:=K) (L:=L) (dk ▸ nl ▸ dv)).trans dk
    · have : IsEmpty (K →ₐ[ZMod p] L) := ⟨fun f ↦ dv (dk ▸ nl ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
      simp [dv]
  · have : IsEmpty (K →+* L) := ⟨fun f ↦ eq (CharP.eq L (charP_of_injective_ringHom f.injective p) inferInstance)⟩
    simp [eq]

#print axioms primeAlgebraHoms
#print axioms prime_degree_hom_count
end Erdos722.SublineEmbeddings
