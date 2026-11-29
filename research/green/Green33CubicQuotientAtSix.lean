import Green33CubicQuotientSurplus

/-! The final odd-size residue class has a nontrivial cubic character.
Both possible squared character parameters are nonsquares modulo five. -/
namespace Green33CrossDilation
open Finset Green33FifthDeficit Green33ReflectionRigidity Green33TernaryDeficit
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem quotient_at_six (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (inj:Function.Injective (fun y:G=>y+y)) (parity:D.card%2=1)
    (size:D.card^2=2*Fintype.card G+3) (phase:D.card%15=6) : False := by
  have m3:D.card%3=0:=by omega
  have square3:D.card^2%3=0:=by rw [pow_two,Nat.mul_mod,m3]
  have div:3∣Fintype.card (AddChar G ℂ):=by rw [AddChar.card_eq];omega
  let _ : Fact (Nat.Prime 3):=⟨by decide⟩
  obtain ⟨χ,ord⟩:=exists_prime_addOrderOf_dvd_card 3 div
  have nz:χ≠0:=by rintro rfl;simp at ord
  have three:=addOrderOf_nsmul_eq_zero χ
  rw [ord] at three
  have cube (a:G):χ a^3=1:=by
    simpa only [AddChar.nsmul_apply,AddChar.zero_apply] using
      congrArg (fun v:AddChar G ℂ=>v a) three
  obtain ⟨s,_,_,prof⟩:=paired_surplus_of_two_extras D stable full inj (by omega)
  simp only [parity] at prof
  have kmod:(D.card:ZMod 5)=1:=by
    have eq:D.card=5*(D.card/5)+1:=by omega
    calc (D.card:ZMod 5)=((5*(D.card/5)+1:ℕ):ZMod 5):=congrArg _ eq
         _=1:=by push_cast;rw [show (5:ZMod 5)=0 by decide];simp
  have bad:∀ x:ZMod 5,x^2≠2 ∧ x^2≠3:=by decide
  obtain p|p:=squared_cubic_character D s stable χ nz cube prof
  · have eq:=congrArg (fun v:ℤ=>(v:ZMod 5)) p
    push_cast at eq
    rw [kmod] at eq
    exact (bad _).1 (eq.trans (by decide))
  · have eq:=congrArg (fun v:ℤ=>(v:ZMod 5)) p
    push_cast at eq
    rw [kmod] at eq
    exact (bad _).2 (eq.trans (by decide))

#print axioms quotient_at_six
end Green33CrossDilation
