import Erdos722PencilAcceptanceRatio
import Erdos722PrimeExponentPunctures
import Mathlib.Tactic.NormNum

/-! A concrete one-in-six acceptance rate for any two distinct points on
the 17-point projective line, with sublines of order four. -/
namespace Erdos722.SublinePencils
open OnePoint Finset TwoPunctures
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem order_sixteen_pencils (q : Fintype.card K=16) :
    ∃ E : Subfield K,letI : Fintype E := Fintype.ofFinite E
                     Nat.card E=4 ∧ ∀ t s : OnePoint K,t≠s →
      Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t}=97920 ∧
      Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil E u s}=16320 := by
  have q' : Nat.card K=2^4 := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨f⟩ := embeds_at_divisor (e:=2) (by decide) (by decide) q'
  let E := f.fieldRange
  let : Fintype E := Fintype.ofFinite E
  have nc : Nat.card E=4 := (Nat.card_congr f.rangeRestrictFieldEquiv.toEquiv).symm.trans
    (GaloisField.card 2 2 (by decide))
  have ec : Fintype.card E=4 := by simpa only [Nat.card_eq_fintype_card] using nc
  have ep : E≠⊤ := by
    intro h
    have eq : Nat.card E=Nat.card K := h ▸ Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    omega
  have dim : Module.finrank E K=2 := Nat.pow_right_injective (by decide : 2≤4) (by
    have pow := Module.card_eq_pow_finrank (K:=E) (V:=K)
    rw [q,ec] at pow
    exact pow.symm)
  refine ⟨E,nc,fun t s ts ↦ ?_⟩
  have ec' : 2<Fintype.card E := by omega
  rw [one_pencil_count E ep ec' t,two_pencil_count E E ep ep ec' ec' ts,
    prime_power_automorphisms 2 (show Fintype.card E=2^2 from ec),
    prime_power_automorphisms 2 (show Fintype.card K=2^4 from q),ec,q,dim]
  decide

#print axioms order_sixteen_pencils
end Erdos722.SublinePencils
