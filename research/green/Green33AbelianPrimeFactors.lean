import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib

/-! Cyclic quotients at every prime divisor of a finite abelian group order. -/
namespace Green33AbelianDefect
open Finset
/-- A prime dividing the order of a finite abelian group supplies an
additive cyclic quotient of that prime order. -/
theorem prime_quotient (G:Type*) [AddCommGroup G] [Fintype G] {p:ℕ} (prime:p.Prime)
    (div:p∣Fintype.card G) : ∃ π:G→+ZMod p,Function.Surjective π := by
  classical
  obtain ⟨ι,inst,n,large,⟨e⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite' G
  letI:∀ i,NeZero (n i):=fun i=>⟨(large i).ne_zero⟩
  let E:G≃+(∀ i,ZMod (n i)):=e.trans (DirectSum.addEquivProd _)
  have order:Fintype.card G=∏ i,n i := by
    rw [Fintype.card_congr E.toEquiv,Fintype.card_pi]
    simp only [ZMod.card]
  rw [order] at div
  obtain ⟨i,_,dv⟩:=(prime.prime.dvd_finsetProd_iff _).mp div
  let ev:(∀ j,ZMod (n j))→+ZMod (n i):=Pi.evalAddMonoidHom _ i
  have sur:Function.Surjective ev := by
    intro a;refine ⟨Function.update 0 i a,?_⟩
    change Function.update (0:∀ j,ZMod (n j)) i a i=a
    simp
  let cast:ZMod (n i)→+ZMod p:=(ZMod.castHom dv (ZMod p)).toAddMonoidHom
  exact ⟨cast.comp (ev.comp E.toAddMonoidHom),(ZMod.castHom_surjective dv).comp (sur.comp E.surjective)⟩
#print axioms prime_quotient
end Green33AbelianDefect
